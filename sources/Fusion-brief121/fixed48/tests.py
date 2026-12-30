"""Independent, offline adversarial audit of the version 1.0 implementation."""
from pathlib import Path
import sys, itertools as it, tempfile, hashlib, json, copy, subprocess, contextlib
from fractions import Fraction as F
import screen
if not __debug__:raise SystemExit('Assertions required')
base=Path(__file__).resolve().parents[1]
law=screen.validate_lock()
tmp=tempfile.TemporaryDirectory()
folder=Path(tmp.name)
doc=folder/'dummy.txt'
doc.write_text('Synthetic test fixture, not physical evidence.')
sha=hashlib.sha256(doc.read_bytes()).hexdigest()
def stub(route):
    d=screen.sample_template(law,route)
    d['case_id']='testrecord'
    d['fuel']='DT' if route=='Q' else 'H'
    for name in d['evidence']:
        d['evidence'][name]={'case_id':d['case_id'],'file':doc.name,'sha256':sha}
    d['upper']=law['upper'].copy()
    d['upper']['pellet_injectors']=0
    d['lower']=law['lower'].copy()
    c=d['cells'][0]
    c.update(start_s=0,end_s=20 if route=='Q' else 120,min_abs_lifted_transform='0.9',lift_sign=1,sup_abs_net_A=99000)
    if route=='Q':
        c.update(min_DT_W=5000000,max_gross_W=4999999)
    else:
        c.update(min_bc_keV_m3='3.06e21',min_W_J=2000000,max_W_J=2000000,source_min_W=2000000,source_max_W=2000000,
                 loss_min_W=2000000,loss_max_W=2000000,Wdot_min_W=0,Wdot_max_W=0)
        d['comparable_peak_upper_keV_s_m3']='1.53e21'
    return d
def test(d):
    return screen.examine(law,d,folder)
n=0
def no(d,msg=None):
    global n
    try:test(d)
    except (ValueError,TypeError,OSError) as e:
        if msg is not None:assert msg in str(e),str(e)
        n+=1
    else:raise AssertionError('false clearance')
def change(d,name,val,msg=None):
    b=copy.deepcopy(d)
    node=b
    keys=name.split('/')
    for k in keys[:-1]:
        node=node[int(k) if k.isdigit() else k]
    node[keys[-1]]=val
    no(b,msg)
q=stub('Q')
r=stub('R')
assert test(q)==1 and test(r)==0
for k,v in law['upper'].items():change(q,'upper/'+k,int(F(v))+1)
for k,v in law['lower'].items():change(q,'lower/'+k,0)
for section in ['fixed_build','cooling_reference','minimum_challenges','evidence']:
    for key in law[section]:change(r,section+'/'+key,None)
for label in ['  Pending ','?','UNKNOWN','--','None',3.1,True,None]:
    change(q,'evidence/geometry_and_build',label)
    change(q,'case_id',label)
for k,v in [('sha256','0'*64),('case_id','different'),('file','./missing'),('file',str(doc))]:
    change(q,'evidence/geometry_and_build/'+k,v)
for k,v in [('upper/T_torus_panels_g',0),('cells/0/max_gross_W',5000000),('cells/0/min_DT_W',True),('fuel','H'),('route','QR'),
            ('cells/0/min_abs_lifted_transform',0),('cells/0/sup_abs_net_A',100000),('upper/gyrotron_count','4.2'),
            ('cells/0/end_s',19),('cells/0/lift_sign',0),('version','v2'),('lower/bare_planar_columns_mm',19000)]:change(q,k,v)
for k,v in [('cells/0/source_min_W',0),('cells/0/max_W_J',10),('cells/0/loss_max_W',2000001),
            ('comparable_peak_upper_keV_s_m3','1.54e21'),('cells/0/min_bc_keV_m3','3.0599999999999e21'),
            ('cells/0/loss_min_W',0),('cells/0/source_max_W',2000001),('cells/0/loss_max_W',None),
            ('upper/mean_axis_radius_m','0.1'),('upper/core_diameter_m','0.5'),('upper/core_height_m','0.01')]:
    change(r,k,v)
x=stub('R');x['upper'].update(core_diameter_m=1,core_height_m='0.01');no(x,'sample')
x=stub('Q')
for k in ('max_abs_nonplanar_A','max_abs_planar_A','max_abs_trim_A','max_abs_divertor_A'):x['upper'][k]=0
no(x,'zero winding')
for key in ('fixed_build','minimum_challenges','cooling_reference'):
    y=screen.sample_template(law,'Q');y[key].clear()
    assert law[key]==screen.validate_lock()[key]
z=copy.deepcopy(law);z['fixed_build']['neutral_beam']=True
try:screen.examine(z,q,folder)
except ValueError as ex:assert 'unregistered' in str(ex)
else:raise AssertionError('replacement law')
x=stub('R');x['upper']['pellet_injectors']=1;x['pellets']=dict(law['pellets'],fuel='H')
assert test(x)==0
for k,v in [('length_mm',[1,2]),('min_spacing_s','0.240'),('velocity_m_s',[300,500]),('trigger','ideal'),('fuel','T')]:
    change(x,'pellets/'+k,v)
# Upward and downward drift false positives. Isolate the pressure coupling.
def drift(b,wmax,d,loss):
    x=stub('R')
    x['cells'][0].update(min_bc_keV_m3=b,min_W_J=1000000,max_W_J=wmax,source_min_W=loss+d,source_max_W=loss+d,
                         Wdot_min_W=d,Wdot_max_W=d,loss_min_W=loss,loss_max_W=loss)
    return x
bad1=drift('9.18e21',1120000,-1000,3000000)
bad2=drift('1e22',2000000,8000,1000000)
for x in [bad1,bad2]:no(x,'inventory drift')
assert test(drift('9.18e21',1223099,-1000,3000000))==0
no(drift('9.18e21','1223098.612509',-1000,3000000),'inventory drift')
x=stub('R');x['cells']=[dict(x['cells'][0],start_s=i,end_s=i+1) for i in range(120)]
assert test(x)==0
for name,val in [('start_s','87.0001'),('start_s','86.9999'),('lift_sign',-1)]:change(x,'cells/87/'+name,val)
x['cells'][22].update(loss_min_W=1000000,loss_max_W=1000000,source_min_W=1000000,source_max_W=1000000)
no(x,'common endpoint')
change(q,'upper/core_diameter_m','0.01','stack wider')
# Common rate projection forces +2 kW on a fixed stock or +2 kW at a saturated drift.
def trace_case(rate,span,reverse=False):
    x=stub('R')
    r=x['cells'][0]
    r.update(end_s=60,max_W_J=2000000+span,source_min_W=1000000,source_max_W=1002000,
             loss_min_W=1000000,loss_max_W=1000000,Wdot_min_W=rate,Wdot_max_W=2000)
    x['cells']=[r,dict(r,start_s=60,end_s=120,source_min_W=1002000,loss_max_W=1002000)]
    if reverse:
        for c in x['cells']:
            for key in ('min_W','max_W'):
                c['source_'+key],c['loss_'+key]=c['loss_'+key],c['source_'+key]
            c['Wdot_min_W'],c['Wdot_max_W']=-c['Wdot_max_W'],-c['Wdot_min_W']
    return x
for direction in [True,False]:
    no(trace_case(0,0,direction),'limiting derivative')
    no(trace_case(1000,120000,direction),'limiting derivative')
    assert test(trace_case(1000,130000,direction))>=0
    assert test(trace_case(2000,240000,direction))>=0
# Individual rates have slack but the stock must be at its maximum as it departs.
x=trace_case(0,120000)
x['cells'][0].update(min_W_J=2120000,max_W_J=2240000,Wdot_min_W=-1000,source_min_W=999000)
x['cells'][1].update(Wdot_min_W=-1000,loss_max_W=1003000)
no(x,'limiting derivative')
x['cells'][1].update(source_min_W=1000000)
assert test(x)>=0
# Compare forward/backward closed projections to enumeration of all small integer paths.
# Integral difference constraints have integral extrema. Use wide rates, common zero slope
# at switches and allow only cases with an actual constant path in this positive test.
cases=0
for caps in it.product([(0,2),(1,2),(1,1),(0,1)],repeat=3):
    rates=[(2,4,-1,1,3,3),(3,4,0,1,3,3),(2,3,-1,0,3,3)]
    for order in it.permutations(rates):
        edges=[(F(1),F(l),F(h),box) for (l,h),box in zip(caps,order)]
        paths=[z for z in it.product(range(3),repeat=4) if all(
            l<=min(z[i:i+2])<=max(z[i:i+2])<=h and
            box[2]<=z[i+1]-z[i]<=box[3] for i,(_,l,h,box) in enumerate(edges))]
        assert screen.trace_bounds(edges)==[(min(col),max(col)) for col in zip(*paths)]
        cases+=1
# Exact independent endpoint oracle. Integer endpoint polytopes have an integer point if nonempty,
# since the coefficient of each variable in S-D-H=0 has unit magnitude.
ranges=[(l,h) for l in range(3) for h in range(l,3)]
tuples=[s+d+h for s,d,h in it.product(ranges,repeat=3)]
def points(v):
    return {(s,d,s-d) for s in range(v[0],v[1]+1) for d in range(v[2],v[3]+1) if v[4]<=s-d<=v[5]}
sets={v:points(v) for v in tuples}
for a,b in it.product(tuples,repeat=2):assert screen.joint(a,b)==bool(sets[a]&sets[b])
# Test strict JSON types, missing evidence and CLI behavior.
def cli(text,want):
    path=folder/'record.json';path.write_text(text)
    p=subprocess.run([sys.executable,'-B',str(base/'fixed48/screen.py'),str(path)],text=True,capture_output=True)
    assert p.returncode==want,(p.stdout,p.stderr)
for z in [q,r]:cli(json.dumps(z),0)
for s in ['{"a": 1, "a":0}', '{"x":NaN}','{"x":Infinity}','{"x":1.0}',json.dumps(bad1),json.dumps(bad2)]:cli(s,2)
for v in [3.1,'  Pending ',False]:
    x=stub('R');x['evidence']['geometry_and_build']=v;cli(json.dumps(x),2)
doc.write_text('changed')
no(r,'different document')
tmp.cleanup()
print(n,'rejection checks,',cases,'path projections,',len(tuples)**2,'joint endpoint cases, 11 command-line probes, 3 template isolation cases and a changed law checked.')
print('No new defect detected by this suite. Synthetic tests only.')
