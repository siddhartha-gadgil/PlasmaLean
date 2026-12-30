"""Rebuild the private standard using pandoc and XeLaTeX, validate one section per page."""
from pathlib import Path
import subprocess as sp, os, re, tempfile, shutil, hashlib
root=Path(__file__).resolve().parent
out=root.parent/'Stellarator-audited.pdf'
env=dict(os.environ, SOURCE_DATE_EPOCH='1798329600',FORCE_SOURCE_DATE='1',TZ='UTC')
with tempfile.TemporaryDirectory(dir=root) as build:
    cwd=Path(build)
    md=(root.parent/'fixed47/Standard.md').read_text()+'\n\n'+(root/'Application.md').read_text()
    tx=sp.check_output(['pandoc','-f','markdown','-t','latex','--wrap=none'],input=md,text=True,env=env)
    sections=tx.split('\\section{')
    count=len(sections)-1
    assert count==20
    parts=[(root.parent/'fixed47/header.tex').read_text().replace('Continuous margins','Use with audit pages A1–A5')]
    for i,p in enumerate(sections[1:],1):
        if i>1:parts.append('\\clearpage\n')
        if i==16:
            parts.append(r'\renewcommand{\thesection}{A\arabic{section}}\setcounter{section}{0}\renewcommand{\thepage}{A\number\numexpr\value{page}-15\relax}'+'\n')
        size={1:(11.7,16),5:(11.2,15),6:(10.7,14.0),9:(11.1,14.5),11:(10.95,14.6),13:(11.3,15.4),14:(11.1,15),15:(11.5,16.0)}.get(i,(10.9,14.3) if i<=15 else (10.8,14.1))
        parts.append('\\fontsize{%s}{%s}\\selectfont\n'%size)
        parts.append('\\section{'+p)
    (cwd/'standard.tex').write_text(''.join(parts)+'\n\\end{document}\n')
    for loop in range(2):
        r=sp.run(['xelatex','-halt-on-error','-interaction=nonstopmode','standard.tex'],cwd=cwd,capture_output=True,text=True,env=env)
        if r.returncode:raise RuntimeError(r.stdout[-1300:])
    bad=[l for l in r.stdout.splitlines() if ('Overfull' in l or 'Missing character:' in l or 'undefined references' in l)]
    pdf=cwd/'standard.pdf'
    pages=sp.check_output(['pdftotext','-layout',str(pdf),'-'],text=True).strip().split('\f')
    for i,t in enumerate(pages,1):
        print(i,len(t),' '.join(t.split('\n')[2:5]).strip()[:68])
    assert len(pages)==count and not bad,(len(pages),bad)
    for i,t in enumerate(pages,1):
        assert re.search(r'(?m)^ *'+(str(i) if i<=15 else 'A'+str(i-15))+r'\s+\w', t), i
    shutil.copyfile(pdf,out)
    print(out.name,hashlib.sha256(out.read_bytes()).hexdigest())
