"""Plot the offline ablation using a complete budget sweep. Optional matplotlib."""
import csv, pathlib, json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
from matplotlib.patches import Patch
base=pathlib.Path(__file__).resolve().parent
data=list(csv.DictReader((base/'reuselab/curve.csv').open()))
def get(name):return [int(x[name]) for x in data]
x=get('cap')
fig,ax=plt.subplots(figsize=(7.0,2.75))
for p in ['right','top','left']:ax.spines[p].set_visible(False)
ax.spines['bottom'].set_color('#8698a4')
ax.set_axisbelow(True)
ax.grid(axis='y',color='#e2e7e9')
for v,label,c,style in [('opt4','Joint optimum','#007568','-'),('greedy_max','Best greedy tie','#bd5c26','--'),('none','No macros','#4b5f78',':')]:
    ax.step(x,get(v),where='mid',color=c,label=label,linestyle=style,linewidth=1.8)
closed=list(csv.DictReader((base/'reuselab/closed.csv').open()))
ax.step(x,[int(v['closed']) for v in closed],where='mid',color='#7859a0',label='Closed optimum',linestyle='-.',linewidth=1.3)
ax.set_xlim(.5,46.5)
ax.set_xticks([1,6,11,17,23,29,35,40,46])
ax.set_ylim(-1400,43300)
ax.set_yticks([0,10000,20000,30000,40000])
ax.yaxis.set_major_formatter(FuncFormatter(lambda y,p:f'{int(y):,}'))
ax.set_xlabel('Description cap per candidate (tokens)',fontsize=9)
ax.set_ylabel('Bytes saved',fontsize=9)
ax.tick_params(labelsize=8,length=0,pad=5)
ax.legend(loc='lower right',frameon=False,fontsize=8)
ax.annotate('5,320 B',xy=(17,36000),xytext=(22,25200),fontsize=9,color='#153556',arrowprops=dict(arrowstyle='->',lw=.9,color='#153556'))
ax.plot([17,17],[33375,38695],lw=1.6,color='#153556',marker='o',markersize=3)
fig.tight_layout(pad=.5)
fig.savefig(base/'paper/curve.pdf',metadata={'CreationDate':None})
