"""Independent cross-checks for design notes. No key, implementation, network or proof toolchain needed."""
from math import comb,log2,prod,factorial
if not __debug__:raise RuntimeError('run with assertions enabled')
U=10**15; q=10**9
for m,base,frac in [(7302,143,45),(6376,69,64)]:
 print('One-key certificate bits at denominator exponent',base,'=',base-log2(m/10000))
 assert m**100 * 2**frac < 10000**100 < m**100 * 2**(frac+1)
for bits in [128,256]:print('log2 public seed pair bound, triple bound',bits,log2(comb(U,2))-bits,log2(comb(U,3))-2*bits)
print('budget',q*U,'aggregate at 10/s x 3 years (one leap day)',1096*86400*10,'days at 1k/s',q/1000/86400,'mean occupancy',q/2**30)
assert 1096*86400*10<q
n=16;copies=(23,14,12,9,6); cut=sum(i*x for i,x in enumerate(copies)); assert cut==89 and sum(copies)==64
assert 64*4-cut==167 and sum([22,22,22,23])==sum([32,32,16,9])==cut
remaining=sum(copies)
for a,sz in zip(copies,[57,35,24,12]):
 cap=comb(remaining,a);print('CNS',remaining,a,sz,cap,log2(cap));assert 2**sz<cap;remaining-=a
assert remaining==copies[-1]
print('type share',2**128*prod(factorial(a) for a in copies)/factorial(64))
f=16*(1024+2048+2047)+5; leaf=32+64*4+21
kg=lambda h:2**h*(leaf+1)-1
assert f==81909 and kg(14)==5079039 and kg(8)==79359
print('tree variants low h8 or h10, top h14 or h16',*[kg(h) for h in [8,10,14,16]])
base=6+f+2*kg(8)+32+167; assert base==240832
for h,idx,total in [(0,32767,base),(1,16383,241252),(5,1023,250552),(7,255,280312),(14,1,5319672)]:
 assert idx==2**(15-h)-1
 assert not h or total==base+kg(h)-199
 print('cutoff, serialized B, Sign pre-C3, extra C3',h,idx*n,total,14-h)
ver=3+16*12+5+3*(cut+21)+30;assert ver==560 and ver-3==557
print('VerifyCore percent of cached short Sign',100*(ver-3)/base)
assert 3*(63-21)+(15-5)==136 and (2*256+1)*(32-16)+16*512==16400 and 2**14*16==262144
wire=32+16*12*n+3*64*n+30*n;old=16+14*13*n+7*35*n+63*n
assert (wire,old)==(6656,7856) and (7*35-3*64)*n+(63-30)*n-(16*12-14*13)*n-16==old-wire==1200
print('wire',wire,old,'short verify',ver)
naive=ver+3*(64*4-cut);assert naive==1061
print('constraints',ver*10298,naive*10298,'difference',(naive-ver)*10298)
print('WOTS scratch KiB',256*((2*64+16+4)*n+16*8)//1024)
assert 256*((2*64+16+4)*n+16*8)==624*1024
C=88283280130048
print('setup log2 calls, unit coefficient log2 contribution',log2(C*U),log2(6*C*U)-128)
print('Note: caps and pre-C3 counts describe the Spec cost model, not every code path.')
