"""Quantitative figure from the original SPD objective, 100-digit Decimal.

The displayed plane is a verified limiting extremizer. No assertion is made
that its finite-epsilon orientation maximizes x_2. Matplotlib only renders.
"""
from pathlib import Path
import sys,json,csv,hashlib,itertools,re
from decimal import Decimal as D,getcontext
OUT=Path(__file__).resolve().parents[1];VIZ=OUT/'figures';VIZ.mkdir(exist_ok=True)
import matplotlib
matplotlib.use('Agg')
matplotlib.rcParams['svg.hashsalt']='TheBlankBeyond-ChoosingTwo'
import matplotlib.pyplot as plt
import numpy as np
getcontext().prec=100
root=D(5).sqrt();z=(3-root)/4;eta=root-2;cstar=(3+root)/6
U=[[(2*z).sqrt(),D(0)],[(eta/2).sqrt(),D('0.5').sqrt()],[(2*z).sqrt(),D(0)],[-(eta/2).sqrt(),D('0.5').sqrt()]]
Q=[[sum((U[i][k]*U[j][k] for k in range(2)),D(0)) for j in range(4)] for i in range(4)]
pairs=list(itertools.combinations(range(4),2))
def matrix(eps,power=1):return [[D(i==j)-(1-eps**D(power))*Q[i][j] for j in range(4)] for i in range(4)]
def residual(K,i,j):
    det=K[i][i]*K[j][j]-K[i][j]**2
    return sum((K[k][k]-(K[k][i]**2*K[j][j]-2*K[k][i]*K[k][j]*K[i][j]+K[k][j]**2*K[i][i])/det for k in range(4)),D(0))
def evaluate(eps):
    K=matrix(eps);e2=1+4*eps+eps*eps;y=6*eps*(1+eps)/e2;rows=[]
    for i,j in pairs:
        det=K[i][i]*K[j][j]-K[i][j]**2;p=det/e2;err=residual(K,i,j)
        rows.append(dict(pair=f'{i+1}{j+1}',determinant=str(det),probability=str(p),residual=str(err),weighted_contribution=str(p*err)))
    assert abs(sum((D(x['probability']) for x in rows),D(0))-1)<D('1e-90')
    assert abs(sum((D(x['weighted_contribution']) for x in rows),D(0))-y)<D('1e-85')
    return K,rows,y,min(D(x['residual']) for x in rows)/y
eps=D('0.001');K,rows,y,ratio=evaluate(eps);A=matrix(eps,D('0.5'))
for i in range(4):
    for j in range(4):assert abs(sum((A[k][i]*A[k][j] for k in range(4)),D(0))-K[i][j])<D('1e-95')
for name,data in [('six_pairs.csv',rows),('curve.csv',[])]:
    if data:
        with (VIZ/name).open('w',newline='',encoding='utf-8') as f:w=csv.DictWriter(f,fieldnames=data[0]);w.writeheader();w.writerows(data)
curve=[]
for n in range(161):
    x=D(n)/20;e=D(10)**(-x);_,_,yy,rr=evaluate(e)
    curve.append(dict(minus_log10_epsilon=str(x),epsilon=str(e),fixed_plane_best_over_mean=str(rr),diagonal_best_over_mean=str((1+4*e+e*e)/(3*(1+e))),cstar=str(cstar)))
with (VIZ/'curve.csv').open('w',newline='',encoding='utf-8') as f:w=csv.DictWriter(f,fieldnames=curve[0]);w.writeheader();w.writerows(curve)
payload=dict(epsilon=str(eps),cstar=str(cstar),gamma=str(3+root),z=str(z),eta=str(eta),U=[[str(v) for v in row] for row in U],Q=[[str(v) for v in row] for row in Q],A=[[str(v) for v in row] for row in A],K=[[str(v) for v in row] for row in K],volume_mean=str(y),best_pair_ratio=str(ratio),six_pairs=rows,precision=100,scope='Fixed limiting-extremal plane regularized to SPD; not asserted finite-epsilon optimizer.',matplotlib=matplotlib.__version__,numpy=np.__version__)
(VIZ/'verified_data.json').write_text(json.dumps(payload,indent=2)+'\n',encoding='utf-8')
# Appended to the preserved 100-digit data generator in the public repository.
from matplotlib.patches import FancyBboxPatch
from matplotlib import colors

INK='#0B0D0C'; IVORY='#F5F1E6'; FOREST='#548675'; BRASS='#BCA16B'; SLATE='#9CAAA3'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False,'svg.fonttype':'path','pdf.fonttype':42,'mathtext.fontset':'stix'})
xx=[float(v['minus_log10_epsilon']) for v in curve]
fixed=[float(v['fixed_plane_best_over_mean']) for v in curve]
diagonal=[float(v['diagonal_best_over_mean']) for v in curve]
gaps=[float(D(v['fixed_plane_best_over_mean'])-D(v['cstar'])) for v in curve]
assert all(g>0 for g in gaps)
with (VIZ/'strict_gap.csv').open('w',encoding='utf-8',newline='') as f:
    w=csv.writer(f);w.writerow(['minus_log10_epsilon','epsilon','fixed_plane_ratio_minus_cstar'])
    for v in curve:w.writerow([v['minus_log10_epsilon'],v['epsilon'],str(D(v['fixed_plane_best_over_mean'])-D(v['cstar']))])

def save(fig,name,dpi=300):
    for ext in ['pdf','svg','png']:
        metadata=({'Author':'The Blank Beyond','Creator':'The Blank Beyond','Title':name.replace('_',' '),'CreationDate':None,'ModDate':None} if ext=='pdf' else {'Creator':'The Blank Beyond','Date':None,'Title':name.replace('_',' ')} if ext=='svg' else {'Author':'The Blank Beyond','Software':'The Blank Beyond (Matplotlib)'})
        fig.savefig(VIZ/(name+'.'+ext),dpi=dpi,facecolor=fig.get_facecolor(),metadata=metadata)
        if ext=='svg':
            svg=VIZ/(name+'.'+ext)
            svg.write_text(re.sub(r'<!DOCTYPE[^>]*>', '',svg.read_text(encoding='utf-8')),encoding='utf-8')
    plt.close(fig)

# Academic output: two clean panels, with the positive gap on a logarithmic axis.
fig=plt.figure(figsize=(7.3,3.8),facecolor='white')
gs=fig.add_gridspec(1,2,left=.09,right=.98,bottom=.31,top=.85,wspace=.45,width_ratios=[1.42,1])
ax=fig.add_subplot(gs[0,0]);ag=fig.add_subplot(gs[0,1])
fig.text(.09,.95,'Same spectrum, different orientations',fontsize=12,fontfamily='DejaVu Serif')
ax.plot(xx,fixed,color='#2A6957',lw=1.8,label='Fixed limiting-extremal plane')
ax.plot(xx,diagonal,color='#9D752B',lw=1.5,label='Diagonal orientation')
ax.axhline(float(cstar),ls='--',color='#38413C',lw=1,label=r'$c_\star=(3+\sqrt{5})/6$')
ax.set(xlim=(0,8),ylim=(.28,1.03),xlabel=r'$-\log_{10}\varepsilon$',ylabel='Best-pair residual / volume mean')
ax.legend(loc='center right',frameon=False,fontsize=7.1);ax.grid(axis='y',alpha=.17)
ag.semilogy(xx,gaps,color='#2A6957',lw=1.8)
ag.set(xlim=(0,8),xlabel=r'$-\log_{10}\varepsilon$',ylabel=r'Fixed-plane ratio $-\ c_\star$')
ag.set_title('Strictly positive gap',fontsize=10,pad=9);ag.grid(axis='y',alpha=.17)
for a in [ax,ag]:a.tick_params(labelsize=8)
fig.text(.09,.165,'Real $4\\times4$ Gram matrices; two columns; spectrum $(1,1,\\varepsilon,\\varepsilon)$.\nOne of 48 limiting-extremal planes. The solid curve is a lower bound for the worst-orientation ratio,\nnot its claimed finite-spectrum optimizer. Every positive spectrum has $x_2/y_2>c_\\star$;\nequality is approached only in a singular limit.',fontsize=7.5,linespacing=1.5,va='top')
save(fig,'academic_figure')

# The public graphic uses actual matrix columns and the six computed pair values.
fig=plt.figure(figsize=(14,12),facecolor=INK)
fig.text(.055,.963,'THE BLANK BEYOND',color=BRASS,fontsize=12,weight='bold')
fig.text(.055,.910,'The Price of Choosing Two',color=IVORY,fontsize=30,fontfamily='DejaVu Serif')
fig.text(.055,.873,'Four real columns. Six pairs. A sharp worst-orientation comparison.',color=SLATE,fontsize=13)
fig.text(.055,.832,'A  Four columns in four dimensions',color=IVORY,fontsize=14,weight='bold')
fig.text(.055,.809,r'Actual columns of $A=I-(1-\sqrt{\varepsilon})Q_0$ at $\varepsilon=0.001$',color=SLATE,fontsize=10.5)
for col in range(4):
    x=.055+col*.113
    fig.patches.append(FancyBboxPatch((x,.660),.096,.132,boxstyle='round,pad=0.003,rounding_size=0.005',transform=fig.transFigure,facecolor='#18221D',edgecolor='#344139',lw=.8))
    fig.text(x+.048,.771,str(col+1),ha='center',color=BRASS,fontsize=13,weight='bold')
    for j in range(4):fig.text(x+.048,.741-j*.022,f'{float(A[j][col]): .4f}',ha='center',color=IVORY,fontsize=10.5,fontfamily='DejaVu Sans Mono')
fig.text(.055,.632,'Coordinates are rounded; no two-dimensional geometry is implied.',color=SLATE,fontsize=9.3)

fig.text(.55,.832,'B  Choose a pair, or sample one',color=IVORY,fontsize=14,weight='bold')
fig.text(.55,.803,'Pair',color=SLATE,fontsize=10);fig.text(.735,.803,'Probability',color=SLATE,fontsize=10,ha='right');fig.text(.947,.803,'Residual error',color=SLATE,fontsize=10,ha='right')
for n,row in enumerate(rows):
    yy=.766-n*.0285;costly=row['pair']=='24'
    color=BRASS if costly else IVORY
    fig.text(.55,yy,'{'+row['pair'][0]+', '+row['pair'][1]+'}',color=color,fontsize=11)
    fig.text(.735,yy,f"{100*float(row['probability']):.5f}%",ha='right',color=color,fontsize=11)
    fig.text(.947,yy,f"{float(row['residual']):.6f}",ha='right',color=color,fontsize=11)
fig.text(.55,.560,f'Volume-sampling mean   {float(y):.8f}',color=IVORY,fontsize=11)
fig.text(.55,.532,f'Best-pair error                    {min(float(v["residual"]) for v in rows):.8f}',color=IVORY,fontsize=11)
fig.text(.55,.505,'This example uses one of the 48 limiting-extremal projectors.\nIt is not asserted to optimize at positive ε.',color=SLATE,fontsize=9.5,linespacing=1.5,va='top')

fig.text(.055,.565,'C  Close is not equal',color=IVORY,fontsize=14,weight='bold')
ax=fig.add_axes([.075,.355,.385,.162],facecolor=INK)
ax.semilogy(xx,gaps,color=FOREST,lw=2)
ax.tick_params(colors=SLATE,labelsize=8)
for spine in ax.spines.values():spine.set_color('#445149')
ax.set_xlabel(r'$-\log_{10}\varepsilon$',color=SLATE,fontsize=9)
ax.set_ylabel(r'Fixed-plane ratio $-\ c_\star$',color=SLATE,fontsize=9)
ax.grid(axis='y',color=SLATE,alpha=.15)
fig.text(.055,.290,'The gap stays positive. The sharp constant\nis approached, never attained, for positive spectra.',color=IVORY,fontsize=10.5,linespacing=1.5,va='top')

fig.text(.55,.412,'D  The question fixes the spectrum first',color=IVORY,fontsize=13.5,weight='bold')
fig.text(.55,.378,'Fix eigenvalues  →  choose worst orientation\n→  choose its best pair',color=SLATE,fontsize=11,linespacing=1.7,va='top')
fig.text(.55,.285,r'$\inf_{\lambda_1\geq\lambda_2\geq\lambda_3\geq\lambda_4>0}\ \frac{x_2(\lambda)}{y_2(\lambda)}$',color=IVORY,fontsize=19)
fig.text(.55,.208,r'$=\ \frac{3+\sqrt{5}}{6}\ \approx\ 0.872677996$',color=BRASS,fontsize=29)
fig.text(.055,.183,'A restricted exact result',color=IVORY,fontsize=14,fontfamily='DejaVu Serif')
fig.text(.055,.145,'Real 4 × 4 Gram matrices. Two columns only.\nThe ratio concerns the worst orientation, not every matrix.',color=SLATE,fontsize=10.5,linespacing=1.6)
fig.text(.055,.060,'PRELIMINARY FINDING  ·  AI-conducted and cross-model AI-reviewed; no human peer review.',color=SLATE,fontsize=9.3)
fig.text(.055,.025,'Discovery is far from over.',color=BRASS,fontsize=10,fontfamily='DejaVu Serif')
save(fig,'public_discovery_graphic',dpi=300)

# Dedicated X/website image: 1600 × 1000, no verification-pipeline clutter.
fig=plt.figure(figsize=(16,10),facecolor=INK)
fig.text(.055,.93,'THE BLANK BEYOND  /  PRELIMINARY FINDING',color=BRASS,fontsize=13,weight='bold')
fig.text(.055,.834,'The Price of\nChoosing Two',color=IVORY,fontsize=48,fontfamily='DejaVu Serif',linespacing=1.16,va='top')
fig.text(.055,.545,'4 real columns  →  6 possible pairs',color=IVORY,fontsize=20)
for n,pair in enumerate(['12','13','14','23','24','34']):
    x=.055+(n%3)*.135;yy=.411-(n//3)*.092
    fig.patches.append(FancyBboxPatch((x,yy),.111,.063,boxstyle='round,pad=0.005,rounding_size=0.008',transform=fig.transFigure,facecolor='#18221D',edgecolor='#3C5045'))
    fig.text(x+.0555,yy+.0315,pair[0]+' + '+pair[1],color=IVORY,fontsize=20,ha='center',va='center')
fig.text(.055,.220,'Volume sampling weights each pair\nby its squared area.',color=SLATE,fontsize=16,linespacing=1.5)
fig.text(.55,.80,'Fix the spectrum. Choose the worst orientation.\nThen choose its best pair: error $x_2$.\nCompare with the volume-sampling mean, $y_2$.',color=IVORY,fontsize=17,linespacing=1.5,va='top')
fig.text(.55,.605,r'$\inf_\lambda\ \frac{x_2(\lambda)}{y_2(\lambda)}$',color=IVORY,fontsize=35)
fig.text(.55,.475,r'$=\ \frac{3+\sqrt{5}}{6}$',color=BRASS,fontsize=57)
fig.text(.55,.370,'0.872677996…',color=IVORY,fontsize=25)
fig.text(.55,.270,'Strictly greater for every positive spectrum.\nSharp only in the limit.',color=IVORY,fontsize=17,linespacing=1.5)
fig.text(.055,.085,'Real 4 × 4 Gram matrices; two-column selection. A worst-orientation comparison, not a per-matrix guarantee.',color=SLATE,fontsize=13)
fig.text(.055,.035,'AI-conducted and AI-reviewed; no human peer review.',color=SLATE,fontsize=11)
fig.text(.945,.035,'Discovery is far from over.',color=BRASS,fontsize=12,ha='right',fontfamily='DejaVu Serif')
fig.savefig(VIZ/'social_1600x1000.png',dpi=100,facecolor=INK,metadata={'Author':'The Blank Beyond','Software':'The Blank Beyond (Matplotlib)'})
plt.close(fig)

(VIZ/'FIGURE_SCOPE.md').write_text('''# Scientific figure scope and reproduction

From the repository root, install requirements-plot.txt and run `python scripts/build_visualization.py`. This computes the actual original residuals with 100-digit Decimal arithmetic and regenerates every plot and table. Then run `python scripts/audit_final_figures.py` for the separately coded inverse-complement recomputation.

The example uses A = I − (1 − sqrt(epsilon)) Q0 and K = AᵀA = I − (1 − epsilon) Q0. Its spectrum is (1,1,epsilon,epsilon). The four displayed columns are actual vectors in R4, printed as coordinate lists rather than projected into a fictitious plane. Q0 is one of the 48 auxiliary extremal projectors.

All probabilities are det(KII)/e2, and all residuals are the original primal Schur-trace residual for the SELECTED pair. The rare pair {2,4} has the singular complementary limiting inverse block. The six probabilities sum to one and their weighted residual is the classical mean. No simulation or generative image model is used.

The fixed-plane ratio is a lower bound for the optimized worst-orientation ratio, not a claimed finite-epsilon optimizer or a fixed-spectrum formula. Its positive gap is resolved on a logarithmic scale. scripts/check_fixed_plane_curve.py also verifies exact rational identities proving the displayed fixed-plane minimum and its positive gap for 0<epsilon<=1; this is not an exact optimized-spectrum formula. No epsilon=0 matrix is plotted as admissible. The universal theorem and projector upper bound establish optimized sharpness. Real n=4, k=2 only; no per-matrix guarantee.

The main public graphic supplies the numerical example; social_1600x1000.png is the dedicated X/website summary. The numerical figure checks use separately coded complementary-inverse arithmetic. They do not constitute human academic peer review.
''',encoding='utf-8')
print(json.dumps(dict(status='GENERATED',example_ratio=str(ratio),positive_gap_rows=len(gaps),outputs=['academic_figure.pdf','academic_figure.svg','academic_figure.png','public_discovery_graphic.pdf','public_discovery_graphic.svg','public_discovery_graphic.png','social_1600x1000.png']),indent=2))

