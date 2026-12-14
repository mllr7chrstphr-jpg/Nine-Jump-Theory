#!/usr/bin/env python3
"""Generate ACSL-annotated verification copies by inserting comments only."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent
out=base/"wp74"
out.mkdir(exist_ok=True)
def insert(s, anchor, annotation):
    assert s.count(anchor)==1, anchor
    return s.replace(anchor,annotation+"\n"+anchor)
def verify(name,s,orig):
    def normalize(x):
        return re.sub(r"\s+","",re.sub(r"/\*@[\s\S]*?\*/","",x))
    assert normalize(s)==normalize(orig),name
    (out/name).write_text(s)
    print(name, "ACSL comments only; source preserved")
for name in ["core63.h","copy62.h","token62.h","core63.c"]:
    orig=(base/name).read_text()
    s=orig
    if name=="copy62.h":
        s=insert(s,"static inline uint64_t aim_copy_step",r"""/*@ requires 0 < filled < total;
            requires total <= 67108864;
            assigns \nothing;
            ensures 0 < \result <= filled;
            ensures \result <= total-filled;
            ensures \result == (filled < total-filled ? filled : total-filled);
            ensures filled+\result == total || filled+\result == 2*filled;
        */""")
    if name=="token62.h":
        s=insert(s,"static inline int aim_token_valid",r"""/*@ assigns \nothing;
            ensures \result == 0 || \result == 1;
            ensures \result != 0 <==>
              (width > 0 && count > 0 && width <= input_remaining &&
               (integer)width * count <= output_remaining);
        */""")
    if name=="core63.c":
        s=insert(s,"static uint32_t read32",r"""/*@ requires \valid_read(p+(0..3));
            assigns \nothing;
            ensures \result == (integer)p[0]+256*(integer)p[1]+
                  65536*(integer)p[2]+16777216*(integer)p[3];
        */""")
        # Isolate bitwise-to-arithmetic conversion in the actual header reader.
        # Each assertion is checked; the existing arithmetic postcondition stays intact.
        read_return="    return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);"
        s=insert(s,read_return,r"""    /*@ assert ((uint32_t)p[1]<<8) == 256*(integer)p[1]; */
    /*@ assert ((uint32_t)p[2]<<16) == 65536*(integer)p[2]; */
    /*@ assert ((uint32_t)p[3]<<24) == 16777216*(integer)p[3]; */
    /*@ assert ((uint32_t)p[0] | ((uint32_t)p[1]<<8)) ==
                (integer)p[0]+256*(integer)p[1]; */
    /*@ assert (((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24)) ==
                65536*(integer)p[2]+16777216*(integer)p[3]; */
    /*@ assert (((uint32_t)p[0] | ((uint32_t)p[1]<<8)) |
                (((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24))) ==
                (integer)p[0]+256*(integer)p[1]+65536*(integer)p[2]+16777216*(integer)p[3]; */""")
        # Pure, recursively defined mathematical cursors; no axioms or assumed validation facts.
        s=insert(s,"int aim_core63_decode",r"""/*@
          logic integer aim_word{L}(uint8_t *p, integer i) =
            (integer)p[i] + 256*(integer)p[i+1] +
            65536*(integer)p[i+2] + 16777216*(integer)p[i+3];
          logic integer aim_in_cursor{L}(uint8_t *p, integer j) =
            j <= 0 ? 4 :
            aim_in_cursor(p,j-1) + 8 + aim_word(p,aim_in_cursor(p,j-1));
          logic integer aim_out_cursor{L}(uint8_t *p, integer j) =
            j <= 0 ? 0 :
            aim_out_cursor(p,j-1) +
              aim_word(p,aim_in_cursor(p,j-1)) *
              aim_word(p,aim_in_cursor(p,j-1)+4);
          predicate aim_checked{L}(uint8_t *p, integer j, integer n, integer e) =
            4 <= aim_in_cursor(p,j) &&
            aim_in_cursor(p,j)+8 <= n &&
            0 <= aim_out_cursor(p,j) <= e &&
            0 < aim_word(p,aim_in_cursor(p,j)) &&
            0 < aim_word(p,aim_in_cursor(p,j)+4) &&
            aim_in_cursor(p,j+1) <= n &&
            aim_out_cursor(p,j+1) <= e;
        */""")
        s=insert(s,"int aim_core63_decode",r"""/*@ requires input == \null || n == 0 || \valid_read(input+(0..n-1));
            requires output == \null || expected == 0 || \valid(output+(0..expected-1));
            requires input == \null || output == \null || n == 0 || expected == 0 ||
                     \separated(input+(0..n-1),output+(0..expected-1));
            assigns output[0..expected-1];
            ensures \result == 0 || \result == 1;
            ensures \result == 1 && output != \null ==>
                (\forall integer j; 0<=j<expected ==> output[j]==\old(output[j]));
        */""")
        s=s.replace("    for(uint32_t j=0;j<count;++j) {",r"""    /*@ loop invariant 0 <= j <= count;
              loop invariant count <= expected <= 67108864;
              loop invariant input != \null && \valid_read(input+(0..n-1));
              loop invariant expected == 0 || (output != \null && \valid(output+(0..expected-1)));
              loop invariant 4 <= i <= n;
              loop invariant 0 <= off <= expected;
              loop invariant i == aim_in_cursor{Pre}(input,j);
              loop invariant off == aim_out_cursor{Pre}(input,j);
              loop invariant \forall integer t; 0 <= t < j ==>
                    aim_checked{Pre}(input,t,n,expected);
              loop assigns j,i,off;
              loop variant count-j;
          */
    for(uint32_t j=0;j<count;++j) {""",1)
        # Explicit one-step facts: checked by WP, not introduced as axioms.
        s=insert(s,"        i+=w; off+=(size_t)w*k;",r"""        /*@ assert i == aim_in_cursor{Pre}(input,j)+8; */
        /*@ assert w == aim_word{Pre}(input,aim_in_cursor{Pre}(input,j)); */
        /*@ assert k == aim_word{Pre}(input,aim_in_cursor{Pre}(input,j)+4); */
        /*@ assert 0 < w && 0 < k; */
        /*@ assert (integer)i+w <= n; */
        /*@ assert (integer)off+(integer)w*k <= expected; */
        /*@ assert aim_in_cursor{Pre}(input,j+1) == (integer)i+w; */
        /*@ assert aim_out_cursor{Pre}(input,j+1) == (integer)off+(integer)w*k; */
        /*@ assert aim_checked{Pre}(input,j,n,expected); */""")
        # Add replay entry facts before the second pair of header reads.
        replay_read="        uint32_t w=read32(input+i),k=read32(input+i+4);"
        assert s.count(replay_read)==2
        before,after=s.rsplit(replay_read,1)
        s=before+r"""        /*@ assert aim_checked{Pre}(input,j,n,expected); */
        /*@ assert i+8 <= n; */
        /*@ assert \valid_read(input+(i..i+7)); */
        /*@ assert \forall integer t; i <= t < i+8 ==> input[t]==\at(input[t],Pre); */
"""+replay_read+after
        replay_total="        size_t total=(size_t)w*k,filled=w;"
        s=insert(s,replay_total,r"""        /*@ assert i == aim_in_cursor{Pre}(input,j)+8; */
        /*@ assert w == aim_word{Pre}(input,aim_in_cursor{Pre}(input,j)); */
        /*@ assert k == aim_word{Pre}(input,aim_in_cursor{Pre}(input,j)+4); */
        /*@ assert 0 < w && 0 < k; */
        /*@ assert (integer)i+w <= n; */
        /*@ assert (integer)off+(integer)w*k <= expected; */""")

        # The validated prefix is established in the first loop, then carried
        # across replay. Every assertion/invariant remains a WP proof goal.
        anchor="    i=4;off=0;\n    for(uint32_t j=0;j<count;++j) {"
        s=insert(s,anchor,r"""    /*@ assert i==n && off==expected; */
    /*@ assert i == aim_in_cursor{Pre}(input,count); */
    /*@ assert off == aim_out_cursor{Pre}(input,count); */
    /*@ assert \forall integer t; 0 <= t < count ==>
                    aim_checked{Pre}(input,t,n,expected); */""")
        s=s.replace(anchor,r"""    i=4;off=0;
    /*@ loop invariant 0 <= j <= count;
          loop invariant count <= expected <= 67108864;
          loop invariant input != \null && \valid_read(input+(0..n-1));
          loop invariant expected == 0 || (output != \null && \valid(output+(0..expected-1)));
          loop invariant expected == 0 || \separated(input+(0..n-1),output+(0..expected-1));
          loop invariant 4 <= i <= n;
          loop invariant 0 <= off <= expected;
          loop invariant i == aim_in_cursor{Pre}(input,j);
          loop invariant off == aim_out_cursor{Pre}(input,j);
          loop invariant aim_in_cursor{Pre}(input,count) == n;
          loop invariant aim_out_cursor{Pre}(input,count) == expected;
          loop invariant \forall integer t; 0 <= t < count ==>
                    aim_checked{Pre}(input,t,n,expected);
          loop invariant \forall integer t; 0 <= t < n ==>
                    input[t] == \at(input[t],Pre);
          loop assigns j,i,off,output[0..expected-1];
          loop variant count-j;
      */
    for(uint32_t j=0;j<count;++j) {""")
        s=insert(s,"        memcpy(output+off,input+i,w);",r"""        /*@ assert 0 < w <= total; */
            /*@ assert i+w <= n && off+total <= expected; */
            /*@ assert output != \null; */
            /*@ assert \valid_read(input+(i..i+w-1)); */
            /*@ assert \valid(output+(off..off+w-1)); */
            /*@ assert \separated(input+(i..i+w-1),output+(off..off+w-1));
        */""")
        s=s.replace("        while(filled<total) {",r"""        /*@ loop invariant w <= filled <= total;
              loop invariant 0 < w;
              loop invariant off+total <= expected;
              loop invariant total <= 67108864;
              loop invariant 0 <= off <= expected;
              loop invariant output != \null;
              loop invariant \valid(output+(0..expected-1));
              loop invariant \valid(output+(off..off+total-1));
              loop assigns filled,output[off..off+total-1];
              loop variant total-filled;
          */
        while(filled<total) {""")
        # Preserve the immutable input explicitly through the inner copy loop.
        s=s.replace("              loop invariant total <= 67108864;\n",r"""              loop invariant total <= 67108864;
              loop invariant expected == 0 || \separated(input+(0..n-1),output+(0..expected-1));
              loop invariant \forall integer t; 0 <= t < n ==> input[t] == \at(input[t],Pre);
""")

        s=insert(s,"            memcpy(output+off+filled,output+off,step);",r"""            /*@ assert 0 < step <= filled; */
                /*@ assert filled+step <= total; */
                /*@ assert \valid_read(output+(off..off+step-1)); */
                /*@ assert \valid(output+(off+filled..off+filled+step-1)); */
                /*@ assert \separated(output+(off..off+step-1),
                                  output+(off+filled..off+filled+step-1));
            */""")
        s=insert(s,"    return 0;\n}",r"""    /*@ assert i == aim_in_cursor{Pre}(input,count); */
    /*@ assert off == aim_out_cursor{Pre}(input,count); */
    /*@ assert i == n && off == expected; */""")
    verify(name,s,orig)
