"""Independent check of final exposure table and document by direct Decimal powers."""
import csv,decimal,fitz,re
from pathlib import Path as P
from decimal import Decimal as D
decimal.getcontext().prec=65
assert __debug__
A=D(100)
mlo,mhi=D('9.1093e-31'),D('9.1095e-31')
mu,eps=D('1.2567e-6'),D('8.8543e-12')
e=D('1.602176634e-19')
Gam=30*e**4/(16*D('3.1416')*eps**2)
C=Gam*mlo**5/(D('.251')*mhi**2*(mu*e)**7)
# rearrange D/T >= C area b^7/(P^5 d^6)
src=P('scratch/c121/front.tex').read_text()
details=P('collision121.md').read_text()
B=[D('2.02692e24'),D('1.8885e24')]
for i,T in enumerate([20,120]):
 assert B[i]==[33782*6*10**19,18885*10**20][i]
 b=D('.1'); P0=D('100000')
 minwidth=(C*A*b**7*T/(B[i]*P0**5))**(D(1)/6)*10**6
 assert D([149,203][i])<minwidth<D([150,204][i])
 print(T,'s lower width threshold in micrometres',minwidth)
 for ix,d in enumerate([D('1e-5'),D('1e-4'),D('.001')]):
  t=B[i]*P0**5*d**6/(C*A*b**7)
  s=(C*A*b**7*T/(B[i]*d**6))**(D(1)/5)
  q=(B[i]*P0**5*d**6/(C*A*T))**(D(1)/7)
  row=[line for line in src.splitlines() if '&' in line and r'\\' in line and ('mm &' in line or r'$\mu$m &' in line)][ix].split('&')
  sr=D(row[i+1].replace(',',''))*1000
  qr=D(row[i+3].strip().rstrip('\\'))
  assert sr<s<sr+1 and qr-D('.000001')<q<qr
  assert str(int(sr)) in details and str(qr)[1:] in details
  if ix==1:
   assert D(['1.801','1.678'][i])>t
   assert C*A*b**7/(P0**5*d**6)>D('1.126e24')
  print(' ',d,'m. Seconds',str(t)[:14], 'Pa',str(s)[:14], 'T',str(q)[:14])
d=fitz.open('Fusion-brief121.pdf')
s=fitz.open('Stellarator-audited.pdf')
assert len(d)==32
urls=[r[1] for r in list(csv.reader(open('fixed47/sources.tsv'),delimiter='\t'))[1:]]
assert all(x in {a['uri'] for p in d for a in p.get_links()} for x in urls)
assert all(l['uri'].startswith('https://') for p in d for l in p.get_links())
for i,p in enumerate(d):
 assert p.get_text().strip() and p.rect.width>590
 pix=p.get_pixmap()
 if i>=12: assert pix.samples==s[i-12].get_pixmap().samples
 assert all(x[0]>=2 and x[2]<p.rect.width-2 for x in p.get_text('words'))
print('Checked table, all 32 rendered pages, public source register and exact appendix pixels')

