#include <stdio.h>
#include <stdlib.h>
#include <complex.h>
#include <math.h>
static int R, LX, NF, NFAC; static int *order_, *range_, *nready, **ready; static int *ftype, (*fdat)[16];
static double *DEL, *TH, *TET; static double complex *RBR; static int col[256]; static long long nodes = 0;
#define TH3(a,b,c) TH[((a)*LX+(b))*LX+(c)]
#define TET6(A,B,E,C,D,F) TET[(((((A)*LX+(B))*LX+(E))*LX+(C))*LX+(D))*LX+(F)]
static int pr(int x) { return x * (x + 2); }
static long long fdiv(long long a, long long b) { long long q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static long long pmod(long long a, long long b) { long long m = a % b; return m < 0 ? m + b : m; }
static int tri(int x, int y, int z) { return (x + y + z) % 2 == 0 && z <= x + y && x <= y + z && y <= x + z; }
static int qadm(int a, int b, int c) { return tri(a, b, c) && a + b + c <= 2 * (R - 2); }
static double complex vloc(const int *J, const int *T) {
  /* combinations(range(5),3) order: 012 013 014 023 024 034 123 124 134 234 */
  int j012 = J[0], j013 = J[1], j014 = J[2], j023 = J[3], j024 = J[4], j034 = J[5], j123 = J[6], j124 = J[7],
      j134 = J[8], j234 = J[9];
  int a[6] = {j234, T[0], j123, T[4], j012, T[3]}, b[6] = {T[3], j014, T[2], j034, T[1], j234};
  int c[5] = {j124, j134, j013, j023, j024};
  long long P = fdiv(-pr(T[4]) + pr(T[3]) - pr(T[2]) - pr(T[0]) + pr(j013) + pr(j123) + pr(j134) + pr(j234), 2);
  long long s = fdiv((j123 + j134 - T[0]) + (j034 + j023 - T[1]) + (j234 + j024 - T[1]) + (j013 + j034 - T[2])
                     + (j024 + j012 - T[3]) + (j012 + j023 - T[4]), 2);
  double complex tot = 0;
  for (int x = 0; x <= 2 * (R - 2); x++) {
    if (!qadm(a[0], b[0], x)) continue;
    double pt = 1.0;
    for (int t = 0; t < 5; t++) {
      double th = TH3(a[t + 1], b[t + 1], x);
      double te = TET6(a[t], a[t + 1], x, b[t + 1], b[t], c[t]);
      pt *= (th == 0.0) ? 0.0 : te / th;
    }
    tot += DEL[x] * RBR[(a[0] * LX + b[0]) * LX + x] * pt;
  }
  double complex qP = cexp(_Complex_I * M_PI * (double)P / (2.0 * R));
  double sg = pmod(s, 2) ? -1.0 : 1.0;
  return sg * qP * tot;
}
/* vtab: the vertex table vloc(J, T) for all colours J[0..9], T[0..4] in {0..R-2} (J[0] slowest), raw complex doubles
   to stdout, after the same table header as oi_sum.c. */
int main(void) {
  if (scanf("%d %d", &R, &LX) != 2) return 1;
  DEL = malloc(sizeof(double) * LX); TH = malloc(sizeof(double) * LX * LX * LX);
  TET = malloc(sizeof(double) * LX * LX * LX * LX * LX * LX); RBR = malloc(sizeof(double complex) * LX * LX * LX);
  for (int i = 0; i < LX; i++) scanf("%lf", &DEL[i]);
  for (int i = 0; i < LX * LX * LX; i++) scanf("%lf", &TH[i]);
  for (int i = 0; i < LX * LX * LX * LX * LX * LX; i++) scanf("%lf", &TET[i]);
  for (int i = 0; i < LX * LX * LX; i++) { double re, im; scanf("%lf %lf", &re, &im); RBR[i] = re + _Complex_I * im; }
  int c = R - 1; long long tot = 1; for (int k = 0; k < 15; k++) tot *= c;
  double complex *out = malloc(sizeof(double complex) * tot);
  for (long long n = 0; n < tot; n++) {
    int d[15]; long long m = n; for (int k = 14; k >= 0; k--) { d[k] = m % c; m /= c; }
    out[n] = vloc(d, d + 10);
  }
  fwrite(out, sizeof(double complex), tot, stdout);
  return 0;
}
