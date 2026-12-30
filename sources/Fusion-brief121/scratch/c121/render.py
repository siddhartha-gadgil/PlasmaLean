"""From project root. Requires XeLaTeX with the original fonts and PyMuPDF."""
from pathlib import Path as P
from hashlib import sha256
import subprocess as sp,os,csv,fitz,re
from collections import Counter
p=P('scratch/c121')
for d,f in ((P('fixed47'),'LOCK.sha256'),(P('.'),'fixed48/AUDIT.sha256')):
 for l in (d/f).read_text().splitlines():
  h,s=l.split()
  assert sha256((d/s).read_bytes()).hexdigest()==h
urls=[r[1] for r in list(csv.reader(open('fixed47/sources.tsv'),delimiter='\t'))[1:]]
title='A compact stellarator for one continuous discharge'
tex=P('fixed47/header.tex').read_text().replace(r'\setmainfont{P052}',r'\setmainfont{P052-Roman.otf}[BoldFont=P052-Bold.otf,ItalicFont=P052-Italic.otf,BoldItalicFont=P052-BoldItalic.otf]').replace(r'\usepackage{fontspec',r'\usepackage{tikz,fix-cm}\usepackage{fontspec').replace('The fixed stellarator problem | Version 1.0',title).replace(r'RESEARCH STANDARD\quad 1.0','RESEARCH REPORT').replace('27 DEC 2026','30 DEC 2026').replace('One discharge','Research cycle 121').replace('Common physics and hardware','Standard 1.0').replace('Continuous margins','No discharge verified').replace(r'{sea}\thepage',r'{sea}R\thepage').replace('headheight=15pt','headheight=20pt')
tex+=(p/'front.tex').read_text()
for i,url in enumerate(urls,1):
 tex=tex.replace(r'\source{%02d}'%i,r'\source{%02d}'%i+'{'+url.replace('_',r'\_')+'}')
(p/'report.tex').write_text(tex)
os.environ.update(SOURCE_DATE_EPOCH='1798588800',FORCE_SOURCE_DATE='1',TZ='UTC')
with (p/'texbuild.log').open('w') as out:
 sp.run(['xelatex','-halt-on-error','-interaction=nonstopmode','report.tex'],cwd=p,stdout=out,stderr=sp.STDOUT,check=True)
d=fitz.open(p/'report.pdf')
print('Front matter',len(d))
for pg in d:
 print(pg.number+1,' '.join(pg.get_text().split())[54:121], 'bottom',round(max(b[3] for b in pg.get_text('blocks') if b[1]<780)), 'words',len(pg.get_text('words')))
assert len(d)==12
source=fitz.open('Stellarator-audited.pdf')
d.insert_pdf(source)
titles=['One continuous discharge','Decision rule','Finite launches and evolutions','Inventory and duration','Assessing the supplied paper','A finite gas from current sheets','Stability and averaged displacements','Collision cost of counterflow','Full-clock bounds','Physics and meters','Windings and structures','Experiments and benchmark']
std=['The fixed stellarator problem','What counts as success','State and field equations','Collision and reaction laws','Transfer, materials and data','Two power meters, one ledger','Central pressure and time','Fixed equipment and structure','Heat, exhaust and nuclear safety','Permitted actuators and sensors','Stability and proof obligations','How to audit a candidate','Checks that can reject a design','What operating devices establish','Engineering and physics references']
audit=['Which histories count','Transfers and timing','Physical boundaries and central tube','Energy and the active checker','Limiting slopes and winding width']
toc=[];nl=[]
for i,prefix,group,header in [(0,'R',titles,'Research and evidence'),(12,'',std,'Fixed standard 1.0'),(27,'A',audit,'Application audit')]:
 nl.append(dict(startpage=i,prefix=prefix,style='D',firstpagenum=1))
 toc.append([1,header,i+1])
 for j,t in enumerate(group,1):toc.append([2,f'{prefix}{j}   {t}',i+j])
d.set_toc(toc)
d.set_page_labels(nl)
d.set_metadata(dict(title=title,author='Private stellarator research project',subject='Equations, engineering limits, audit and progress through cycle 121',keywords='fusion, stellarator, physics, control, stability, kinetic theory'))
out='Fusion-brief121.pdf'
d.save(out,garbage=4,deflate=True,no_new_id=True)
d.close()
d=fitz.open(out)
for i in range(20):
 assert d[12+i].get_text()==source[i].get_text()
 assert sorted(l['uri'] for l in d[12+i].get_links())==sorted(l['uri'] for l in source[i].get_links())
front=set(l['uri'] for i in range(12) for l in d[i].get_links())
print('Missing links',set(urls)-front)
assert not set(urls)-front
assert [pg.get_label() for pg in d]==['R'+str(i) for i in range(1,13)]+[str(i) for i in range(1,16)]+['A'+str(i) for i in range(1,6)]
assert d.get_toc()==toc
print('Verified texts, labels, bookmarks and source destinations',P(out).stat().st_size)

