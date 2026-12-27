// Exact rational helpers (BigInt) and outward integer tables, unit S = 2^20. No floating point in any returned bound.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a};
class F{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error('div0');if(d<0n){n=-n;d=-d}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g}
 add(o){return new F(this.n*o.d+o.n*this.d,this.d*o.d)}sub(o){return new F(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new F(this.n*o.n,this.d*o.d)}div(o){return new F(this.n*o.d,this.d*o.n)}
 cmp(o){const v=this.n*o.d-o.n*this.d;return v>0n?1:v<0n?-1:0}
 floor(){let q=this.n/this.d;if(this.n<0n&&q*this.d!==this.n)q-=1n;return q}ceil(){let q=this.n/this.d;if(this.n>0n&&q*this.d!==this.n)q+=1n;return q}
 num(){return Number(this.n*(1n<<60n)/this.d)/2**60}toString(){return this.d===1n?`${this.n}`:`${this.n}/${this.d}`}}
const f=(a,b=1)=>new F(a,b),ONE=f(1),ZERO=f(0),max=(a,b)=>a.cmp(b)>=0?a:b,min=(a,b)=>a.cmp(b)<=0?a:b;
const S=2**20,SB=f(S),dn=q=>Number(q.mul(SB).floor()),up=q=>Number(q.mul(SB).ceil());
// isqrt floor for BigInt
const isq=n=>{if(n<2n)return n;let x=BigInt(Math.floor(Math.sqrt(Number(n))))+2n;for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
// cos(pi q), 0<=q<=1: fixed point 2^-100, Taylor to x^48/48!; |error| < 2^-80 (see note)
const P=100n,PI=(3141592653589793238462643383279502884197n<<P)/(10n**39n);
function cosB(q){const x=PI*q.n/q.d,x2=(x*x)>>P;let t=1n<<P,s=t;for(let m=1n;m<=24n;m++){t=-((t*x2)>>P)/((2n*m-1n)*(2n*m));s+=t}
 const e=1n<<20n,sh=P-20n;const lo=(s-e)>>sh,hi=-((-(s+e))>>sh);return[Number(lo),Number(hi)]}
const FL=x=>Math.floor(x/S),CE=x=>Math.ceil(x/S); // x integer, |x|<2^53: exact (division by a power of two)
// z-edges i/N with sqrt(1-z^2) rounded down/up
function edges(N){if(S%N)throw Error('N');const z=[],lo=[],hi=[];for(let i=0;i<=N;i++){const v=S/N*i,w=BigInt(S)**2n-BigInt(v)**2n,r=isq(w);z.push(v);lo.push(Number(r));hi.push(Number(r*r===w?r:r+1n))}return{z,lo,hi}}
const parse=s=>{const[a,b]=String(s).split('/');return f(BigInt(a),BigInt(b||1))};
module.exports={F,f,ONE,ZERO,max,min,S,dn,up,isq,cosB,FL,CE,edges,parse};
