"""Independent reference for the core63 wire format, not a proof of C."""
LIMIT=67108864

def parse(data,expected):
    if type(data) is not bytes or type(expected) is not int or not 0<=expected<=LIMIT:
        return None
    if not 4<=len(data)<=4+9*LIMIT:return None
    count=int.from_bytes(data[:4],"little")
    if count>(len(data)-4)//9 or count>expected:return None
    cursor=4
    remaining=expected
    tokens=[]
    for _ in range(count):
        if len(data)-cursor<8:return None
        width=int.from_bytes(data[cursor:cursor+4],"little")
        repeat=int.from_bytes(data[cursor+4:cursor+8],"little")
        cursor+=8
        if not width or not repeat or width>len(data)-cursor:return None
        length=width*repeat
        if length>remaining:return None
        tokens.append((data[cursor:cursor+width],repeat))
        cursor+=width
        remaining-=length
    if cursor!=len(data) or remaining:return None
    return tokens

def decode(data,expected,old):
    if type(old) is not bytes or len(old)!=expected:raise ValueError("buffer size")
    tokens=parse(data,expected)
    if tokens is None:return 1,old
    return 0,b"".join(pattern*count for pattern,count in tokens)
