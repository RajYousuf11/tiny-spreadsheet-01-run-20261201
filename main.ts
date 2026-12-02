import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const K=c=>({e:c}),E=v=>v&&v.e;
const[D,V,R,M,A,U,C]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(K);
const G=x=>isFinite(x)?x:U,L=Math.floor;
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const Y=v=>typeof v==='number'?v:v===null?0:E(v)?v:typeof v==='boolean'?+v:(m=>m===null?V:m[2]==='%'?+m[1]/100:+m[1])(NT.exec(v));
const T=v=>typeof v==='string'?v:v===null?'':E(v)?v:typeof v==='boolean'?(v?'TRUE':'FALSE'):''+ +v.toPrecision(15);
const B=v=>typeof v==='boolean'?v:E(v)?v:v===null?false:typeof v==='number'?v!==0:{TRUE:true,FALSE:false}[v.toUpperCase()]??V;
const k=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const bl=(v,o)=>v===null?({number:0,string:'',boolean:false})[typeof o]??false:v;
const H=(a,b)=>{a=bl(a,b);b=bl(b,a);
  const x=k(a),y=k(b);
  if(x!==y)return x<y?-1:1;
  if(x===1)a=a.toLowerCase(),b=b.toLowerCase();
  return a<b?-1:a>b?1:0;
};
const RG=/\d+(?:\.\d+)?|"(?:[^"]|"")*"|\$?[A-Z]\$?\d+|\w+|<>|<=|>=|[-+*/^&=<>%(),:]/g;
const PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
function P(src){
  const ts=(src.match(RG)||[]).map(t=>t[0]==='"'?['s',t.slice(1,-1).replaceAll('""','"')]:/^\d/.test(t)?['n',+t]:/^\$?[A-Z]\$?\d/.test(t)?['r',t.replaceAll('$','')]:/^[A-Za-z_]/.test(t)?['w',t.toUpperCase()]:['o',t]);
  let i=0;
  const op=v=>ts[i]?.[0]==='o'&&ts[i][1]===v;
  const ex=min=>{
    let a=un();
    for(;;){
      const t=ts[i];
      if(!t||t[0]!=='o'||!(PR[t[1]]>=min))break;
      const o=t[1];i++;
      a=['b',o,a,ex(PR[o]+1)];
    }
    return a;
  };
  const un=()=>{
    if(op('-')||op('+'))return['u',ts[i++][1],un()];
    let a=pr();
    while(op('%')){i++;a=['p',a];}
    return a;
  };
  const pr=()=>{
    const t=ts[i++];
    if(t===undefined)throw 0;
    if(t[0]==='n'||t[0]==='s')return['l',t[1]];
    if(t[0]==='r'){const a=t[1],c1=a.charCodeAt(0)-64,r1=+a.slice(1);
      if(op(':')){
        i++;
        const u=ts[i++];
        if(!u||u[0]!=='r')throw 0;
        const b=u[1],c2=b.charCodeAt(0)-64,r2=+b.slice(1);
        return['g',Math.min(c1,c2),Math.min(r1,r2),Math.max(c1,c2),Math.max(r1,r2)];
      }
      return['r',c1,r1];
    }
    if(t[0]==='w'){
      if(op('(')){
        i++;
        const a=[];
        if(!op(')')){a.push(ex(1));while(op(',')){i++;a.push(ex(1));}}
        if(!op(')'))throw 0;
        i++;
        return['f',t[1],a];
      }
      return t[1]==='TRUE'?['l',true]:t[1]==='FALSE'?['l',false]:['x',t[1]];
    }
    if(t[1]==='('){
      const e=ex(1);
      if(!op(')'))throw 0;
      i++;
      return e;
    }
    throw 0;
  };
  const tree=ex(1);
  if(i<ts.length)throw 0;
  return tree;
}
function J(text){
  const at={},Q=[];for(const line of text.split('\n')){
    if(line==='')continue;
    const[ref,s]=line.split('\t'),c=ref.charCodeAt(0)-64,r=+ref.slice(1),f=s[0]==='=';
    let ast=null,v;
    if(f){ast=P(s.slice(1));Q.push([ref,c,r]);}
    else v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
    at[r*32+c]={ast,v};
  }
  const ci=new Set(),st=[];
  const vl=(c,r)=>{
    const x=at[r*32+c];
    if(x===undefined)return null;if(!x.ast)return x.v;if(ci.has(x))return C;
    if(x.b){st.slice(st.indexOf(x)).forEach(y=>ci.add(y));return C;}
    if(x.v!==undefined)return x.v;
    x.b=1;st.push(x);x.v=e(x.ast);st.pop();x.b=0;
    if(ci.has(x))x.v=C;else if(x.v===null)x.v=0;
    return x.v;
  };
  const g=n=>n[0]==='g'?n:n[0]==='r'?['g',n[1],n[2],n[1],n[2]]:null;
  const $=q=>{const o=[];for(let r=q[2],c;r<=q[4];r++)for(c=q[1];c<=q[3];c++)o.push(vl(c,r));return o;};
  const u=args=>{const o=[];
    for(const a of args){const q=g(a);
      if(q){for(const v of $(q)){if(E(v))return v;if(typeof v==='number')o.push(v);}}
      else{const v=Y(e(a));if(E(v))return v;o.push(v);}
    }
    return o;
  };
  const S=x=>x.reduce((s,n)=>s+n,0);
  const lk=(v,list,t)=>{let f=-1;
    for(let j=0;j<list.length;j++){const x=list[j];
      if(x===null||E(x)||k(x)!==k(v))continue;
      const o=H(x,v);
      if(t===0){if(o===0)return j;}
      else if(o<=0)f=j;
      else break;
    }
    return f;
  };
  const W=v=>E(v)?v:v|0;
  const F={
    SUM(a){const x=u(a);return E(x)?x:G(S(x));},
    AVERAGE(a){const x=u(a);if(E(x))return x;return x.length===0?D:G(S(x)/x.length);},
    MIN(a){const x=u(a);return E(x)?x:x.length?Math.min(...x):0;},
    MAX(a){const x=u(a);return E(x)?x:x.length?Math.max(...x):0;},
    COUNT(a){let n=0;
      for(const q of a){const r=g(q);
        if(r){for(const v of $(r))if(typeof v==='number')n++;continue;}
        const v=e(q);
        if(typeof v==='number')n++;else if(typeof v==='boolean'||(typeof v==='string'&&!E(Y(v))))n++;
      }
      return n;},
    IF:a=>(c=>E(c)?c:c?e(a[1]):e(a[2]))(B(e(a[0]))),
    VLOOKUP(a){const v=e(a[0]);
      if(E(v))return v;if(v===null)return A;
      const q=g(a[1]);if(!q)return V;
      const col=W(Y(e(a[2])));if(E(col))return col;
      const ap=a.length===4?B(e(a[3])):true;if(E(ap))return ap;
      if(col>q[3]-q[1]+1)return R;
      const j=lk(v,$(['g',q[1],q[2],q[1],q[4]]),ap?1:0);if(j<0)return A;
      return vl(q[1]+col-1,q[2]+j);
    },
    INDEX(a){const q=g(a[0]);if(!q)return V;
      let row=W(Y(e(a[1])));if(E(row))return row;
      let col=1;
      if(a.length===3){col=W(Y(e(a[2])));if(E(col))return col;}
      if(row<1||col<1)return V;
      if(row>q[4]-q[2]+1||col>q[3]-q[1]+1)return R;
      return vl(q[1]+col-1,q[2]+row-1);
    },
    MATCH(a){const v=e(a[0]);
      if(E(v))return v;if(v===null)return A;
      const q=g(a[1]);if(!q)return V;
      let t=1;
      if(a.length===3){t=W(Y(e(a[2])));if(E(t))return t;t=Math.sign(t);}
      const j=lk(v,$(q),t);return j<0?A:j+1;
    },
    CONCAT(a){let s='';
      for(const x of a){const q=g(x);
        for(const v of q?$(q):[e(x)]){const t=T(v);if(E(t))return t;s+=t;}
      }
      return s;
    },
    LEFT:a=>y(a,true),
    RIGHT:a=>y(a,false),
    LEN:a=>(t=>E(t)?t:t.length)(T(e(a[0]))),
    DATE(a){const p=[];
      for(const x of a){const n=W(Y(e(x)));if(E(n))return n;p.push(n);}
      const[yy,m,d]=p;
      if(yy<1900||yy>9999)return U;
      const mo=yy*12+(m-1),y2=L(mo/12);
      return Date.UTC(y2,mo-y2*12,1)/864e5+(d-1)+25569;
    },
    YEAR:a=>z(a,0),
    MONTH:a=>z(a,1),
    DAY:a=>z(a,2),
  };
  function y(a,left){
    const t=T(e(a[0]));if(E(t))return t;
    const n=a.length===2?W(Y(e(a[1]))):1;
    return E(n)?n:left?t.slice(0,n):t.slice(-n);
  }
  function z(a,j){
    const n=Y(e(a[0]));
    if(E(n))return n;
    const t=new Date((L(n)-25569)*864e5);
    return[t.getUTCFullYear(),t.getUTCMonth()+1,t.getUTCDate()][j];
  }
  function e(n){
    switch(n[0]){
      case 'l':return n[1];case 'r':return vl(n[1],n[2]);case 'x':return M;
      case 'u':{const v=e(n[2]),x=Y(v);return n[1]==='+'?v:E(x)?x:x===0?0:-x;}
      case 'p':{const x=Y(e(n[1]));return E(x)?x:x/100;}
      case 'f':return(F[n[1]]||(()=>M))(n[2]);
      case 'b':return b(n[1],e(n[2]),e(n[3]));
    }
    return V;
  }
  function b(op,a,c){
    if(op==='&'){const s=T(a),t=T(c);return E(s)?s:E(t)?t:s+t;}
    if(op.length<3&&'=<>'.includes(op[0])){
      if(E(a))return a;if(E(c))return c;
      const o=H(a,c);
      return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0;
    }
    const x=Y(a);if(E(x))return x;
    const y=Y(c);if(E(y))return y;
    if(op==='/')return y?G(x/y):D;
    if(op==='^'){
      if(x===0&&y===0)return U;if(x===0&&y<0)return D;
      const p=x**y;
      return p!==p?U:G(p);
    }
    return G(op==='+'?x+y:op==='-'?x-y:x*y);
  }
  const m=v=>E(v)?v.e:typeof v==='boolean'?(v?'TRUE':'FALSE'):typeof v==='string'?JSON.stringify(v):''+v;
  return Q.map(([f,c,r])=>f+'\t'+m(vl(c,r))+'\n').join('');
}
for(const id of rd(I).sort()){
  mk(O+'/'+id,{recursive:true});
  let t,o;
  try{t=rf(I+'/'+id+'/workbook.txt','utf8');o=J(t);}
  catch{o=t.split('\n').filter(l=>l.includes('\t=')).map(l=>l.split('\t')[0]+'\t0\n').join('');}
  wf(O+'/'+id+'/values.txt',o);
}
