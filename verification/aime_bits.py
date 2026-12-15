"""Restricted symbolic bit packing checker.
For independent unsigned fields, establishes OR of shifted fields equals
their exact integer sum, with no truncation, when occupied ranges are disjoint.
No concrete sampling is used for acceptance.
The requested source widths and shifts must come from a trusted caller.
"""
def check_pack(word_bits, fields):
    if type(word_bits) is not int or not 1<=word_bits<=4096:
        return False
    if not isinstance(fields,list) or not 1<=len(fields)<=word_bits:
        return False
    occupied=0
    for field in fields:
        if not isinstance(field,(tuple,list)) or len(field)!=2:
            return False
        width,shift=field
        if type(width) is not int or type(shift) is not int:
            return False
        if width<=0 or shift<0 or width+shift>word_bits:
            return False
        mask=((1<<width)-1)<<shift
        if occupied & mask:return False
        occupied |= mask
    return True

def check_le32(fields):
    """Check exactly the requested little-endian layout, not arbitrary packing."""
    return (isinstance(fields,list) and fields==[[8,0],[8,8],[8,16],[8,24]]
            and check_pack(32,fields))
