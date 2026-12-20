# Why seven is the maximum

Let $C=\{\cos(2\pi r)\mid r\in\mathbb Q\}$ and $Y=a+bX$ with $ab\ne0$. Fix any seven distinct points of $C\times C$ on this line. We will show that **both intercepts belong to the seven points** and that, for $\varphi=(1+\sqrt5)/2$,

$$
\{2|a|,2|a/b|\}\in \big\{\{1,\varphi\},\{1,\varphi^{-1}\}\big\}.\qquad (1)
$$

This rules out eight points, since we could then choose seven omitting an intercept.

[Lean statements](../Sept.lean) · [Equality example](#the-sixteen-lines) · [Certificate checks](../scripts/README.md)

## 1. Separate the powers of two

Write each coordinate as $(\omega+\omega^{-1})/2$ and let $N=2^t d$, with $d$ odd, be the least common multiple of the orders. Two points determine $a,b$ in the cyclotomic field. If $t\ge2$, raising roots to the power $1+N/2$ sends each coordinate to itself or its negative. The negative sign occurs exactly when the order has 2-part $2^t$. Assign a sign to zero using its root as well.

Two points share a sign pair $(\epsilon,\eta)$, so the conjugates of $(a,b)$ are $(\eta a,\epsilon\eta b)$. Every nonzero coordinate must follow these signs. Changing one sign forces that coordinate to vanish, while changing both forces $a=0$.

If $t\ge3$, some nonzero coordinate has negative sign, since zero has order four. Swap axes if needed to put it on the $X$-axis. Discard points with a zero coordinate, leaving at least five. The automorphism $\rho$ of exponent $1+N/4$ gives $\rho(X)^2=1-X^2$. The common sign on the other axis gives either $\rho(Y)^2=Y^2$ throughout or $\rho(Y)^2=1-Y^2$ throughout. Call this polynomial in $X$ after substitution $F(X)$, and put $c=\rho(a), B=\rho(b)$. Then

```math
[F(X)-c^2-B^2(1-X^2)]^2=4c^2 B^2(1-X^2).
```

This polynomial equation has degree at most four and cannot be an identity. Its right side has a simple zero at 1. Thus $t\le2$.

Now work in $F=\mathbb Q(\zeta_d)$. Each axis has a single type on its nonzero coordinates. With $\xi^d=1$, the new first coordinate is

- **T** for orders with 2-part 1 or 2, taking $x=2X=\pm(\xi+\xi^{-1})$.
- **H** for orders with 2-part 4, taking $x=2X/i=\xi-\xi^{-1}$, choosing the inverse root if necessary.

Treat a zero on a T axis separately. On an H axis it corresponds to $\xi=1$. Transform $Y$ in the same way. Two points give

```math
y=A+B x,\qquad A,B\in F^\times .
```

See [Signs](../Sept/Signs.lean) and [Descent](../Sept/Descent.lean).

## 2. Keep more information than the residue

Localize $\mathbb Z[\zeta_d]$ at a prime above 2, with local ring $\mathcal O$ and residue field $E$. The automorphism $\sigma$ squaring the odd-order roots satisfies $\sigma(w)\equiv w^2\bmod 2\mathcal O$. This holds on the original ring and preserves denominators outside the prime. Define

```math
\delta(w)=\frac{w^2-\sigma(w)}2\in\mathcal O,\qquad
 \delta^2(w)=\delta(\delta(w)).
```

The roots of $Z^d-1$ remain distinct by separability. A reduced trace determines the reduced root up to inversion. Hence two nonzero coordinates on the same axis with the same reduction agree up to sign. Only $0,\pm2$ on T and $0$ on H can reduce to zero. A residue class on either axis contains at most three points. Fixing one point excludes at most four others that agree with it on either axis modulo the prime. A second point differing on both axes gives $B\in\mathcal O^\times$ and $A\in\mathcal O$.

Call a point **ordinary** if it has no zero on a T axis. Ordinary points have distinct reduced abscissae and distinct reduced ordinates. A collision on one axis would imply a collision on the other since $B$ is a unit. Distinct points would then be negatives of each other, contradicting $A\ne0$.

Use the exact identities

```math
\delta(w+z)=\delta(w)+\delta(z)+wz,\qquad
 \delta(wz)=\delta(w)z^2+\sigma(w)\delta(z)
```

For a base coordinate $x_{\ast}$ before the optional T sign, put $G=\delta(x_{\ast})$.

- T gives $G=1$ and $\delta(G)=0$.
- H gives $G=\xi^{-2}-1$, $G^2=x_{\ast}^2(G+1)$ and $\delta(G)=-G$.

For $w=\alpha x_{\ast}$ with $\alpha$ a unit, put

```math
r=\alpha^2,\quad k=\delta(\alpha)/\alpha^2,\quad p=\delta(k),\quad g=rG .
```

Before reduction, $\delta(w)=kw^2+(1-2k)g$. From now on we reuse symbols for their reductions in $E$ when working in characteristic two. Applying the identities again gives

```math
\begin{aligned}
 \overline{\delta(w)}&=kw^2+g,\\
 \overline{\delta^2(w)}&=p w^4+k^2g^2+k w^2g+
 \begin{cases}0&\text{in T},\\r g&\text{in H}.\end{cases}
 \end{aligned}\qquad (2)
```

Indeed $\delta(w^2)$, $\delta(1-2k)$ and $\delta(g)$ reduce to $0,k^2,r^2\delta(G)$ respectively. In T we have $g=r$. In H we have

```math
g^2=w^2(g+r).
```

Absorb the T sign into $\alpha$. Negating $\alpha$ replaces $k$ by $1-k$ before reduction, so in $E$ the change is

```math
(k,p)\longmapsto(k+1,p+k^2+k).\qquad (3)
```

See [Reduce](../Sept/Reduce.lean), [Jets](../Sept/Jets.lean) and [Scale](../Sept/Scale.lean).

## 3. Exclude a nonunit intercept

Suppose $\bar A=0$. Take $w=x$ and $z=y/B=w+A/B$ before reduction. In $E$ they agree. Write $g,h$ for their correction terms in (2), $m$ for the sum of their two $k$ parameters, and $1,s=\bar B^{-2}$ for the squares of the scaling factors. Then

```math
g+h=m w^2+e,\qquad e=\overline{\delta(A/B)},
```

**TT.** Here $g+h=1+s$. If $e\ne1+s$, each of four sign pairs gives at most one ordinary point. Otherwise a nonzero residue forces $m=0$, possible for at most two sign pairs by (3). Each pair gives at most two ordinary points since

```math
\eta(y^2-2)=\sigma(A)+\epsilon\sigma(B)(x^2-2),\qquad \epsilon,\eta=\pm1
```

has nonzero linear coefficient $2\eta AB$ after substituting $y=A+Bx$. All points of zero residue, including exceptions, have both coordinates in $\{0,\pm2\}$. Three such points would give $3A=0$ by summing ordinates. Thus there are at most six points.

**HH or HT.** Put H first and write $P=mw^2+e$. Using $g^2+w^2g=w^2$ gives

```math
P^2+w^2P=
 \begin{cases}
 (1+s)w^2 &\text{in HH},\\
 (1+s)w^2+s^2 &\text{in HT}.
 \end{cases}
```

This quadratic in $w^2$ is independent of the T sign since $m^2+m$ is invariant. Unless it vanishes identically it gives at most two ordinary points. An identity in HT would require $e=s$ and $e=1+s$. In HH it forces $e=0,s=1$, hence $\bar B=1$. The original H coordinates then agree up to sign. Each line $y=\pm x$ meets our line in at most one point. Even allowing the HT exception leaves fewer than seven.

See [Nonunit](../Sept/Nonunit.lean).

## 4. Normalize at a unit intercept

In $\mathcal O$ set

```math
u=\frac{B}{A}x,\qquad v=\frac{y}{A},\qquad \boxed{v=1+u}.
```

The plus sign matters before reduction. In particular

```math
\delta(v)=\delta(u)+u,\qquad
 \delta^2(v)=\delta^2(u)+(1+u)\delta(u).
```

Use $(r,k,p,g)$ for $u$ and $(s,l,q,h)$ for $v$ in (2), incorporating any T signs into $B/A$ and $1/A$. In $E$ we have $rs\ne0$. Put

```math
K=k^2+k,\qquad L=l^2+l,\qquad t=K+L.
```

Here $t$ is a field element. The two constraints become

```math
\begin{aligned}
 g+h &= k u^2+l v^2+u=:P,\\
 0&=\overline{\delta^2(u)}+\overline{\delta^2(v)}+v(ku^2+g).
 \end{aligned}\qquad (4)
```

Distinct ordinary points give distinct $u$ and distinct $v$.

## 5. Two H axes

Adding $g^2=u^2(g+r)$ and $h^2=v^2(h+s)$ and using $u^2+v^2=1$ gives

```math
g=P^2+v^2P+r u^2+s v^2,\qquad h=g+P.
```

The leading terms of $g$ are $tu^4+u^3$. For $t=0$, the equation $g^2+u^2(g+r)=0$ is monic of degree six. For $t\ne0$, substitute (2) in the second equation of (4) and eliminate the squares of $g,h$ to get

```math
0=p u^4+q v^4+k^2r u^2+l^2s v^2+
       (r+K u^2)g+(s+L v^2)h+v(ku^2+g).
```

Its leading term is $t^2u^6$. Both cases allow at most six points. See [HH](../Sept/HH.lean).

## 6. One H axis and one T axis

Put H first, so $h=s$ and $g=P+s$. Define

```math
\begin{aligned}
 a_0&=1+K+l^2,\qquad b_0=r+s+l,\\
 U&=p+q+K(k+l)+(K+l)t,\\
 c_0&=p+(r+K)(k+1+s)+k^2r+l^2s^2+(K+l)(K+r+s+s^2).
 \end{aligned}
```

For each T sign, ordinary values of $v$ are common zeros of

```math
\begin{aligned}
 Q(v)&=t v^4+v^3+b_0v^2+v+K+r+s^2+s,\\
 W(v)&=U v^4+a_0 v^2+(b_0+1)v+c_0.
 \end{aligned}\qquad (5)
```

Indeed $Q=g^2+u^2(g+r)$. In the second constraint of (4), replace $g^2$ by $u^2(g+r)$, then add $(K+l)Q$ to remove the cubic term. This gives $W$.

Switching signs replaces $(l,q)$ with $(l+1,q+L)$, preserves $t,U$ and adds 1 to both $a_0,b_0$. Each sign gives at most four values since the cubic coefficient of $Q$ is 1. Four values force $W=0$ identically. Otherwise $UQ+tW$ would be a cubic with four roots if $U\ne0$, or $W$ itself would have degree at most two if $U=0$. The opposite sign then has a monic quadratic $W$. Thus at most six ordinary points occur.

Seven points require the exception $y=0$. Then $u=-1$ before reduction, so $\delta(u)=1$ and $\delta^2(u)=0$. Applying (2) to the H coordinate gives $g=1+k,r=K,p=k^2r$. Consequently

```math
t=r+l^2+l,\quad a_0=1+r+l^2,\quad b_0=r+s+l,\quad
 c_0=t s^2+(r+l)s.\qquad (6)
```

Changing the T sign now adds $v^2+v+s$ to $W$.

**Four plus two.** For the sign giving four values, $W=0$ forces $a_0=0,b_0=1$, hence $r=1+l^2,s=l^2+l,t=l+1$. For the other sign the two values must annihilate both $v^2+v+s$ and $tv^4+v^3+v+s^2+s$. The remainder of the latter modulo the former has linear coefficient $t+s=r\ne0$.

**Three plus three.** If $U=0$, both versions of $W$ must vanish identically, contradicting their difference. For $U\ne0$, put

```math
\begin{aligned}
 V(v)=UQ(v)+t W(v)&=U v^3+D v^2+J v+M,\\
 D&=U b_0+t a_0,\qquad J=U+t(b_0+1),\\
 M&=U(s^2+s)+t c_0 .
 \end{aligned}
```

The three roots also annihilate $UW+(Uv+D)V$, of degree at most two. Its coefficients give

```math
a_0 U+J U+D^2=0,\quad
 (b_0+1)U+M U+D J=0,\quad
 c_0 U+D M=0.\qquad (7)
```

Using (6) for $l$ and $l+1$ gives six polynomials in $\mathbb F_2[r,s,l,U]$. The [HT certificate](../Sept/HTCheck.lean) expresses $U^2$ as a sum of monomial multiples of these polynomials of total degree at most 15. This forces $U=0$, a contradiction. No division by $t$ is needed.

See [HT](../Sept/HT.lean) and [MixedBound](../Sept/MixedBound.lean).

## 7. Two T axes

Here $g=r,h=s$ for ordinary points. For a fixed sign pair write

```math
m=k+l,\quad d=l+r+s,\quad
 c_3=k,\quad c_2=kr+ls+k,\quad c_1=r,\quad c_0=k^2r^2+l^2s^2+ls+r .
```

The constraints (4) become

```math
m u^2+u+d=0,\qquad
 (p+q)u^4+c_3u^3+c_2u^2+c_1u+c_0+q=0 .
```

Each sign pair gives at most two points, and two require $m\ne0$. Even when $m=0$, the first equation gives

```math
u^2=d^2+m^2u^4,\quad u=d+md^2+m^3u^4,\quad
 u^3=d^3+m(1+md)u^4 .
```

The second equation reduces to $\alpha u^4+\beta=0$ with

```math
\begin{aligned}
 \alpha &=p+q+c_3m(1+md)+c_2m^2+c_1m^3,\\
 \beta &=c_0+q+c_3d^3+c_2d^2+c_1(d+md^2).
 \end{aligned}\qquad (8)
```

A **double class** (two points with this sign pair) forces $\alpha=\beta=0$ since fourth powers are injective. For a single point, raise the quadratic in $u$ to the fourth power and multiply by $\alpha^2$ to obtain

```math
m^4\beta^2+\alpha\beta+d^4\alpha^2=0 .\qquad (9)
```

**Neither intercept.** Seven points would require three double classes. Two of them would have both signs reversed relative to one another. They have the same $m$, and their $\alpha$ coefficients sum to $m^2(m+1)$ by (3) and (8). Thus $m=1$. Both remaining classes have $m=0$, ruling out a third double class.

**At least one intercept.** Swap axes so that $y=0$ occurs. Then $u=-1$ before reduction and the T formula gives

```math
k+r=1,\qquad p+k^2r^2+kr=0
```

Label its sign $i=1$. The two choices are then

```math
k=r+i,\qquad p=r^4+r^2+i(r^2+r),\qquad i=0,1.\qquad (10)
```

Write $l=\ell+j$ and $q=q_0+j(\ell^2+\ell)$ for $j=0,1$.

- With one intercept, six ordinary points remain. The first double class in the order $00,01,10,11$ determines $q_0$ from $\beta=0$, since its coefficient is 1.
- With both intercepts, the point with $x=0$ has $v=1$ before reduction, so $\delta(v)=\delta^2(v)=0$. Label its sign $j=0$. This gives $\ell=s$ and $q_0=s^4+s^2$. Five ordinary points remain.

Let $n_{ij}\in\{0,1,2\}$ count ordinary points by sign pair. For every tuple of the indicated sum, take both generators from (8) for each double class and the left side of (9) for each singleton. Set

```math
H=rs\prod_{n_{ij}=2}m_{ij}.
```

This factor is nonzero. For each polynomial $f$ below, the certificates express $(Hf)^2$ as a sum of monomial multiples of those generators, within the given total degree.

| Ordinary points | Tuples | Variables | Degree | Targets $f$ |
|---|---:|---|---:|---|
| 6 | 10 | $r,s,\ell$ | 16 | $r+1,\ s+1,\ \ell^2+\ell$ |
| 5 | 16 | $r,s$ | 20 | $r^4+r,\ s^4+s,\ (r+1)(s+1)$ |

The [checker](../Sept/Checker.lean) verifies each polynomial identity over an arbitrary field of characteristic two. [Combine](../Sept/Combine.lean) covers the possible tuples. The [generation script](../scripts/generate.py) finds witnesses by row reduction over $\mathbb F_2$ with one column per monomial. The degree limits bound certificate sizes only.

Thus the targets vanish. With one intercept, $r=s=1$ and $\ell\in\mathbb F_2$. All quadratics $mu^2+u+d=0$ have coefficients in $\mathbb F_2$ and hence all roots in $\mathbb F_4$ inside an algebraic closure. Six distinct reductions are impossible. With both intercepts, $r,s$ are nonzero elements of $\mathbb F_4$ and at least one is 1. If both were 1, the same argument would exclude five distinct reductions.

## 8. Lift the intercepts

We have $x=2X,y=2Y,A=2a,B=b$. The doubled intercepts $x_0=-A/B,y_0=A$ are nonzero signed traces of type T with

```math
r=\bar x_0^{-2},\qquad s=\bar y_0^{-2}.
```

Their reductions lie in $\mathbb F_4^\times$ and exactly one is 1. If $\theta=\bar\xi+\bar\xi^{-1}$ is such a reduction, $\theta^4=\theta$ gives $\bar\xi^4=\bar\xi^{\pm1}$. Odd orders are preserved, so the order divides 3 or 5. Order 1 would give zero. Order 3 corresponds precisely to $\theta=1$ by the polynomial $Z^2+Z+1$. In characteristic zero the absolute trace values are therefore 1 on one axis and $\varphi$ or $\varphi^{-1}$ on the other.

This proves necessity and the upper bound. See [Lift](../Sept/Lift.lean) and [Main](../Sept/Main.lean). Lean also establishes finiteness through an [auxiliary bound of nine](../Sept/Nine.lean) and checks the [upper bound for the candidate lines](../Sept/Sharp.lean) separately.

## The sixteen lines

Take $y=\varphi(x-1)$ in doubled coordinates. With $\zeta=e^{2\pi i/60}$ put $d_i=\zeta^i+\zeta^{-i}$. Then $d_6=\varphi$ and $d_j=d_6(d_i-1)$ for

```math
(0,6),\ (4,8),\ (6,10),\ (10,15),\ (12,18),\ (15,24),\ (16,28)
```

These identities follow by reduction modulo $\Phi_{60}$, as in [check_identities.py](../scripts/check_identities.py). The abscissae are distinct since cosine decreases strictly on $[0,\pi]$. Lean gives a [trigonometric proof](../Sept/Witness.lean).

Independent reflections and swapping axes give eight lines. Conjugation by $\zeta\mapsto\zeta^7$ sends $\varphi$ to $-\varphi^{-1}$ and gives the other eight. These account for every allowed pair of intercepts. For the equation in roots of unity each point gives four ordered pairs except the one with a coordinate at an endpoint, which gives two. The symmetries preserve this count. Thus the maximum is $6\cdot4+2=26$, and every other line under the hypotheses gives at most $6\cdot4=24$.
