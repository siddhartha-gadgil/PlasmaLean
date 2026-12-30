"""Conservative screen for version 1.0. No result of this script is a discharge certificate."""
from pathlib import Path
import argparse, hashlib, json, re, sys, copy
from decimal import Decimal
from fractions import Fraction as F
HERE = Path(__file__).resolve().parents[1]/'fixed47'
PIN = '9fc95bf950c6186e0ea83cd2be11fae75db6baa578a8501c78e51e0a564c543a'
def require(ok, text):
    if not ok:
        raise ValueError(text)

def unique(items):
    result = {}
    for k,v in items:
        require(k not in result, f'duplicate key {k}')
        result[k]=v
    return result

def reject_constant(token):
    raise ValueError('nonfinite numeric token')

def read(path):
    return json.loads(Path(path).read_text(),object_pairs_hook=unique,parse_float=Decimal,parse_constant=reject_constant)

def num(x, signed=False):
    require(type(x) in (int,str,Decimal) and
            re.fullmatch(r'-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d{1,3})?',str(x)),
            f'expected finite decimal, got {x!r}')
    q=F(x)
    require(signed or q>=0, f'negative unsigned quantity {x}')
    return q

def validate_lock():
    path=HERE/'LOCK.sha256'
    require(hashlib.sha256(path.read_bytes()).hexdigest()==PIN,'different lock file')
    for line in path.read_text().splitlines():
        expected,name=line.split('  ',1)
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==expected,
                f'changed frozen file {name}')
    return read(HERE/'limits.json')

def identity(value):
    return json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)

def valid_label(v):
    if type(v) is not str or not v.isprintable():
        return False
    value=v.casefold().strip()
    collapsed=''.join(c for c in value if c.isalnum())
    return any(c.isalpha() for c in value) and collapsed not in {
        'none','missing','na','null','false','true','nan','unknown','pending','tbd','todo',
        'notavailable','tbc','notapplicable','unspecified','placeholder','unverified','inf','infinity'}

def keys(d,names):
    require(type(d) is dict and set(d)==set(names),'missing or unexpected fields in record')

def sample_template(law,route):
    row=dict.fromkeys(['start_s','end_s','min_abs_lifted_transform','lift_sign','sup_abs_net_A']+
                      (['min_DT_W','max_gross_W'] if route=='Q' else
                       ['min_bc_keV_m3','min_W_J','max_W_J','source_min_W','source_max_W',
                        'Wdot_min_W','Wdot_max_W','loss_min_W','loss_max_W']))
    return copy.deepcopy({'version':law['version'],'case_id':None,'route':route,'fuel':None,
            'fixed_build':law['fixed_build'],'minimum_challenges':law['minimum_challenges'],
            'cooling_reference':law['cooling_reference'],
            'upper':dict.fromkeys(law['upper']),'lower':dict.fromkeys(law['lower']),
            'pellets':None,'evidence':{k:dict.fromkeys(['case_id','file','sha256']) for k in law['evidence']},
            'comparable_peak_upper_keV_s_m3':None,'cells':[row]})

def verify_evidence(d,folder):
    """File existence and identity only, never a substantive review."""
    folder=Path(folder).resolve(strict=True)
    hashes={}
    for name,meta in d['evidence'].items():
        keys(meta,['case_id','file','sha256'])
        require(meta['case_id']==d['case_id'],f'unmatched record for {name}')
        label=meta['file']
        require(valid_label(label) and not Path(label).is_absolute(),f'missing relative path for {name}')
        file=(folder/label).resolve(strict=True)
        require(file.is_relative_to(folder) and file.is_file() and file.stat().st_size>0,
                f'absent dossier for {name}')
        if file not in hashes:
            with file.open('rb') as stream:
                data=hashlib.sha256()
                for block in iter(lambda:stream.read(65536),b''):
                    data.update(block)
                hashes[file]=data.hexdigest()
        require(hashes[file]==meta['sha256'],f'different document for {name}')

def geometry(law,cap):
    """Necessary tube containment in the outer bounding cylinder. Full shape remains a separate check."""
    radius=num(cap['core_diameter_m'])/2
    half_height=num(cap['core_height_m'])/2
    limit=num(cap['mean_axis_radius_m'])
    # Maximum over 0 <= R <= min(radius,limit) of R min(R,radius-R,H/2)^2.
    r=min(limit, radius-min(radius/2,half_height))
    q=r*min(r,radius-r,half_height)**2
    pi_hi=F('3.141592653589794')
    require(2*pi_hi**2*q>num(law['R']['central_m3']),
            'nominal axis and fixed sample cannot fit the envelope')

def intersect_rates(a,b):
    return tuple((min if i%2 else max)(v,w) for i,(v,w) in enumerate(zip(a,b)))

def slope(box):
    sl,sh,dl,dh,ll,lh=box
    return max(dl,sl-lh),min(dh,sh-ll)

def joint(a,b):
    """Each tuple encloses source, derivative, gross loss in that order."""
    sl,sh,dl,dh,ll,lh=intersect_rates(a,b)
    return (sl<=sh and dl<=dh and ll<=lh and max(ll,sl-dh)<=min(lh,sh-dl))

def trace_bounds(edges):
    """Closed projections contain every attainable path. The separate forward test tracks strictness."""
    n=len(edges)
    nodes=[edges[0][1:3]]
    traces=[slope(edges[0][3])]
    for first,second in zip(edges,edges[1:]):
        nodes.append((max(first[1],second[1]),min(first[2],second[2])))
        traces.append(slope(intersect_rates(first[3],second[3])))
    nodes.append(edges[-1][1:3])
    traces.append(slope(edges[-1][3]))
    for direction,indices in ((1,range(n)),(-1,reversed(range(n)))):
        for i in indices:
            dt,A,B,rates=edges[i]
            a,b=slope(rates)
            start,stop=(i,i+1) if direction==1 else (i+1,i)
            if direction<0:a,b=-b,-a
            l,u=nodes[start]
            x,y=nodes[stop]
            nodes[stop]=max(x,l+dt*a),min(y,u+dt*b)
            require(nodes[stop][0]<=nodes[stop][1],'no continuous inventory path')
    for i,(dt,A,B,rates) in enumerate(edges):
        a,b=slope(rates)
        l,u=nodes[i]
        x,y=nodes[i+1]
        mean_low,mean_high=max(a,(x-u)/dt),min(b,(y-l)/dt)
        require(mean_low<=mean_high,'no admissible mean drift')
        # Extreme means force the corresponding constant rate almost everywhere.
        low=b if mean_low==b else a
        high=a if mean_high==a else b
        for j in (i,i+1):
            lt,ht=traces[j]
            lt,ht=max(lt,low),min(ht,high)
            fixed_min=nodes[j][1]==A
            fixed_max=nodes[j][0]==B
            if fixed_min and j==i or fixed_max and j!=i:lt=max(0,lt)
            if fixed_max and j==i or fixed_min and j!=i:ht=min(0,ht)
            require(lt<=ht,f'incompatible limiting derivative on cell {i} at node {j}')
    return nodes

def examine(law,d,folder):
    """Input cells enclose entire closed intervals including uncertainties and both jump traces."""
    require(identity(law)==identity(validate_lock()),'unregistered standard')
    route=d['route']
    require(route in ('Q','R'),'choose one operating route')
    tpl=sample_template(law,route)
    keys(d,tpl)
    require(type(d['case_id']) is str and valid_label(d['case_id']),'unidentified history')
    for key in ['version','fixed_build','minimum_challenges','cooling_reference']:
        require(identity(d[key])==identity(law[key]),f'rules cannot change ({key})')
    require(d['fuel'] in law[route]['fuel'],'fuel incompatible with route')
    keys(d['evidence'],law['evidence'])
    verify_evidence(d,folder)
    for group in ['upper','lower']:
        keys(d[group],law[group])
        for k,v in law[group].items():
            val=num(d[group][k])
            require((val<=num(v)) if group=='upper' else (val>=num(v)),f'bound not cleared for {k}')
    for k in ('mean_axis_radius_m','core_diameter_m','core_height_m','coil_axis_max_T','main_winding_max_T'):
        require(num(d['upper'][k])>0,'nonpositive '+k)
    for k in ('gyrotron_count','gas_channels','pellet_injectors'):
        require(num(d['upper'][k]).denominator==1,'fractional equipment count')
    cap=d['upper']
    require(any(num(cap[k]) for k in ('max_abs_nonplanar_A','max_abs_planar_A','max_abs_trim_A','max_abs_divertor_A')),
            'zero winding current capacity contradicts transform')
    diag2=num(cap['core_diameter_m'])**2+num(cap['core_height_m'])**2
    for group in ('nonplanar','planar'):
        widths=[num(d['lower'][f'bare_{group}_{direction}_mm']) for direction in ('rows','columns')]
        require(min(widths)<=1000*num(cap['core_diameter_m']),'jacket stack wider than cylinder')
        bare=sum(w*w for w in widths)
        require(bare<=1000000*diag2,'jacket stack diagonal longer than core diagonal')
    if d['fuel']=='DT':
        require(num(cap['T_torus_panels_g'])>0,'zero tritium in D-T case')
    if route=='R':
        geometry(law,cap)
    if not num(d['upper']['gyrotron_count']):
        for k in ('unit_mirror_W','summed_command_W','mirror_full_pulse_J'):
            require(num(d['upper'][k])==0,'RF marked absent but RF bound is nonzero')
    if not num(d['upper']['gas_channels']):
        for k in ('fuel_molecules_s','neon_atoms_s'):
            require(num(d['upper'][k])==0,'gas marked absent but flow recorded')
    p=d['pellets']
    if num(d['upper']['pellet_injectors']):
        a=law['pellets']
        keys(p,a)
        require(p['fuel'] in a['fuel'] and p['fuel'] in d['fuel'],'pellet isotope')
        for k in ('trigger','propellant'):
            require(p[k]==a[k],'pellet '+k)
        for k in ('diameter_mm','length_mm','velocity_m_s'):
            require(type(p[k]) is list and len(p[k])==2 and
                    a[k][0]<=num(p[k][0])<=num(p[k][1])<=a[k][1],'pellet '+k)
        require(num(p['min_spacing_s'])>=num(a['min_spacing_s']),'pellet spacing')
    else:
        require(p is None,'unexpected pellets')
    peak=d['comparable_peak_upper_keV_s_m3']
    if route=='R':
        L=law['R']['multiplier']*max(num(law['R']['reference_floor_keV_s_m3']),num(peak))
    else:
        require(peak is None,'Q has no reference peak')
    require(type(d['cells']) is list and d['cells'],'no certified cells')
    end=F(0)
    margins=[]
    edges=[]
    previous=None
    left_open=False
    prior_rates=None
    sign=None
    for i,row in enumerate(d['cells']):
        keys(row,tpl['cells'][0])
        z={k:num(v,k.startswith('Wdot') or k=='lift_sign') for k,v in row.items()}
        require(z['lift_sign'] in (-1,1) and (sign is None or z['lift_sign']==sign),
                'missing or conflicting lifted transform orientation')
        sign=z['lift_sign']
        require(z['start_s']==end<z['end_s'],f'gap, overlap or zero cell {i}')
        end=z['end_s']
        require(z['min_abs_lifted_transform']>0,'transform not separated from zero')
        require(z['sup_abs_net_A']<law['P']['max_abs_net_plasma_A'],'plasma current clearance')
        if route=='Q':
            gap=z['min_DT_W']-z['max_gross_W']
            require(gap>0,'strict gain not established')
        else:
            blo,wlo,whi=z['min_bc_keV_m3'],z['min_W_J'],z['max_W_J']
            sl,sh=z['source_min_W'],z['source_max_W']
            dl,dh=z['Wdot_min_W'],z['Wdot_max_W']
            ll,lh=z['loss_min_W'],z['loss_max_W']
            require(wlo<=whi and sl<=sh and dl<=dh and ll<=lh,'inverted intervals')
            pressure_floor=3*num(law['R']['J_per_keV'])*num(law['R']['central_m3'])*blo/2
            require(pressure_floor<=whi,'incompatible ion pressure and inventory')
            rates=sl,sh,dl,dh,ll,lh
            if prior_rates is not None:
                require(joint(prior_rates,rates),'no common endpoint source, derivative and loss')
            prior_rates=rates
            # Independent gross debits and source minus derivative must agree.
            # Require both outer enclosures to certify the sign and score.
            require(max(ll,sl-dh)<=min(lh,sh-dl),'disjoint energy ledgers')
            require(min(ll,sl-dh)>0,'loss positivity not established')
            # Absolute continuity also constrains attainable endpoint inventories.
            floor=max(wlo,pressure_floor)
            lo,hi=(floor,whi) if previous is None else (max(floor,previous[0]),min(whi,previous[1]))
            # Strict p.v < 2K on nonzero kinetic energy. Left endpoints may be open.
            left_open=(blo>0 and lo==pressure_floor) or (previous is not None and left_open and lo==previous[0])
            require(lo<hi or (lo==hi and not left_open),'stored energy discontinuity or unattainable floor')
            dt=end-z['start_s']
            edges.append((dt,floor,whi,rates))
            carried=lo+max(dl,sl-lh)*dt
            lo=max(floor,carried)
            left_open=(blo>0 and lo==pressure_floor) or (left_open and lo==carried)
            hi=min(whi,hi+min(dh,sh-ll)*dt)
            require(lo<hi or (lo==hi and not left_open),'incompatible inventory drift')
            previous=lo,hi
            gap=blo*wlo/L-max(lh,sh-dl)
            require(gap>=0,'R power inequality not established')
        margins.append(gap)
    require(end==law[route]['seconds'],'wrong duration')
    if route=='R':trace_bounds(edges)
    return min(margins)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--template',choices=['Q','R'])
    parser.add_argument('file',nargs='?')
    args=parser.parse_args()
    try:
        law=validate_lock()
        if args.template:
            require(args.file is None,'choose one mode')
            print(json.dumps(sample_template(law,args.template),indent=2,ensure_ascii=False))
        elif args.file:
            m=examine(law,read(args.file),Path(args.file).resolve().parent)
            print('No contradiction detected by these interval checks. Evidence and physical feasibility unverified. Conditional margin in W =',m)
        else:
            print(law['version'],'fixed files intact. No discharge evaluated.')
    except (ValueError,KeyError,TypeError,OSError,ArithmeticError,RuntimeError) as exc:
        print('STOP. Screen unresolved or outside limits.',exc,file=sys.stderr)
        sys.exit(2)
