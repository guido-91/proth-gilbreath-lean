#!/usr/bin/env python3
"""Verificación independiente (Claude) de los datos a gran escala.

Calcula, para el prefijo de s semihuecos de los primos < X: H_s, el bloque
bivaluado {0, d} (d >= 2) más largo B_s (fila, d, columna 1-indexada), la fila
de colapso D_s (primera fila con todas las entradas <= 1) y N_s(k), la cantidad
de ventanas de largo k dentro de un bloque {0, d} que contienen algún d.

Uso:  python3 verifica_gran_escala.py X [s] [filas_max]
Ej.:  python3 verifica_gran_escala.py 1000000000            # ~1 min, 1 núcleo
      python3 verifica_gran_escala.py 1000000000 50000000   # s = 5·10^7
Requiere gcc. Memoria ~X/10 bytes.
"""
import os, subprocess, sys, tempfile
C_SOURCE = r"""// Verificación independiente (Claude): B_s, fila, columna, H_s, D_s y N_s(k) para el prefijo de s semihuecos.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#define KMAX 40
int main(int argc,char**argv){
  int64_t X=atoll(argv[1]); int64_t sReq=argc>2?atoll(argv[2]):0; int maxrows=argc>3?atoi(argv[3]):400;
  int64_t r=(int64_t)sqrt((double)X)+2;
  char*small=calloc(r+1,1); int64_t *bp=malloc(sizeof(int64_t)*r); int nb=0;
  for(int64_t i=2;i<=r;i++) if(!small[i]){bp[nb++]=i; for(int64_t j=i*i;j<=r;j+=i) small[j]=1;}
  int64_t cap=X/10+1000000; uint8_t*a=malloc(cap); int64_t s=0, prev=3;
  const int64_t SEG=1<<22; char*seg=malloc(SEG);
  for(int64_t lo=0;lo<X;lo+=SEG){ int64_t hi=lo+SEG; if(hi>X) hi=X; memset(seg,0,hi-lo);
    for(int k=0;k<nb;k++){int64_t p=bp[k]; if(p*p>=hi) break; int64_t st=((lo+p-1)/p)*p; if(st<p*p) st=p*p; for(int64_t j=st;j<hi;j+=p) seg[j-lo]=1;}
    for(int64_t n=(lo<5?5:lo);n<hi;n++) if(!seg[n-lo]){ a[s++]=(uint8_t)((n-prev)/2); prev=n; }
  }
  if(sReq>0 && sReq<s) s=sReq;
  int H=0; for(int64_t j=0;j<s;j++) if(a[j]>H) H=a[j];
  int64_t N[KMAX+1]; memset(N,0,sizeof N);
  int B=0,Brow=-1,Bd=0; int64_t Bcol=0; int D=-1;
  int64_t len=s;
  for(int row=0; row<maxrows && len>0; row++){
    // escanear bloques {0,d} maximales con d>=2 que contienen d
    int cur=-1; int64_t bstart=0, zstart=-1; int anybig=0;
    #define CLOSE(endx) do{ if(cur>=2){ int64_t L=(endx)-bstart; \
        if(L>B||(L==B&&bstart+1<Bcol)){B=L;Brow=row;Bd=cur;Bcol=bstart+1;} \
        /* N(k): ventanas de largo k dentro del bloque que contienen d */ \
        int64_t pos=bstart; int64_t zr=0; int64_t zsub[KMAX+1]; memset(zsub,0,sizeof zsub); \
        for(int64_t q=bstart;q<(endx);q++){ if(a[q]==0) zr++; else { for(int k=1;k<=KMAX&&k<=zr;k++) zsub[k]+=zr-k+1; zr=0; } } \
        for(int k=1;k<=KMAX&&k<=zr;k++) zsub[k]+=zr-k+1; \
        for(int k=1;k<=KMAX&&k<=L;k++) N[k]+=(L-k+1)-zsub[k]; (void)pos; } }while(0)
    for(int64_t j=0;j<len;j++){
      int x=a[j];
      if(x==0){ if(zstart<0) zstart=j; continue; }
      if(x>=2) anybig=1;
      if(x!=cur){ CLOSE(j); cur=x; bstart=(zstart>=0?zstart:j); }
      zstart=-1;
    }
    CLOSE(len);
    if(!anybig && D<0){ D=row; break; }
    for(int64_t j=0;j+1<len;j++){ int d=(int)a[j+1]-(int)a[j]; a[j]=(uint8_t)(d<0?-d:d);} len--;
  }
  printf("s=%lld H=%d B=%d row=%d d=%d col=%lld D=%d T=%d\n",(long long)s,H,B,Brow,Bd,(long long)Bcol,D,B*(H-1));
  for(int k=1;k<=KMAX;k++) if(k==1||k==4||k==10||k==12||k==16||k==20||k==24||k==25||k==28||k==30) printf("N(%d)=%lld\n",k,(long long)N[k]);
  return 0;
}
"""
def main():
    if len(sys.argv) < 2:
        print(__doc__); sys.exit(1)
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "ver.c"); exe = os.path.join(tmp, "ver")
        open(src, "w").write(C_SOURCE)
        subprocess.run(["gcc", "-O3", "-o", exe, src, "-lm"], check=True)
        subprocess.run([exe] + sys.argv[1:], check=True)
if __name__ == "__main__":
    main()
