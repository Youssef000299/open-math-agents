# A077653 : la conjecture de Cloitre est vraie exactement pour les triplets primitifs

**Youssef BERHAYLA (@Youssef000299), avec l'assistance de Claude.**

On considère la suite $z_1=x,\ z_2=y,\ z_3=w$ et $z_{n+3}=|z_{n+2}-z_{n+1}-z_n|$, avec
$x,y,w\in\mathbb N$, et son maximum courant $M(n)=\max_{1\le k\le n} z_k$. Benoit Cloitre
conjecture dans [l'entrée OEIS A077653](https://oeis.org/A077653) que, si la suite est non
bornée, alors $M(n)=\lfloor\sqrt{n+C}\rfloor$ à partir d'un certain rang.

Le triplet $(2,2,4)$ réfute cet énoncé tel qu'il est écrit
([PR 29153](https://github.com/lefttosolve2/open-math-agents/pull/29153)). Ce dossier
répond complètement à la question. Soit $g=\gcd(x,y,w)$, et supposons la suite non bornée.

> **Théorème 1** (`restricted`). Si $g=1$, il existe $N$ et $C$ tels que
> $M(n)=\lfloor\sqrt{n+C}\rfloor$ pour tout $n>N$.
>
> **Théorème 2** (`general`). Dans tous les cas, il existe $N$ et $C$ tels que
> $M(n)=g\,\lfloor\sqrt{n+C}\rfloor$ pour tout $n>N$.
>
> **Théorème 3** (`cloitre_iff`). La formule de Cloitre est vraie à partir d'un certain rang,
> pour un certain $C$, **si et seulement si** $g=1$.

Les trois théorèmes sont vérifiés par Lean 4.33.1 avec Mathlib (espace de noms
`OMA.A077653Restricted` dans [`Restricted.lean`](Restricted.lean)). Ils réutilisent les
définitions `seq` et `maxUpTo` de l'énoncé officiel du site
(`statements/oeis-a077653.lean`, par @Dugongue). Le noyau n'utilise que les axiomes
`propext`, `Classical.choice` et `Quot.sound`.

## Démonstration

**1. Un potentiel décroissant.** Pour une fenêtre $(a,b,c)=(z_n,z_{n+1},z_{n+2})$, on pose
$D_n=c-a$. Le terme suivant vaut $|c-b-a|=|D_n-b|$, donc

$$D_{n+1}=|D_n-b|-b .$$

Si $D_n\le b$, alors $D_{n+1}=-D_n$. Si $D_n>b$, alors $D_{n+1}=D_n-2b$, qui est compris
entre $-b$ et $D_n$. Dans tous les cas $|D_{n+1}|\le|D_n|$, avec inégalité stricte lorsque
$1\le b<D_n$. L'entier $|D_n|$ finit donc par valoir une constante $\delta$.

**2. Le cas $\delta=0$.** Alors $z_{n+2}=z_n$ à partir d'un certain rang. La suite est
périodique de période 2, donc bornée, ce qui est exclu.

**3. Le cas $\delta>0$ force $\delta=1$ lorsque $g=1$.** Si $D_n=-\delta$, alors
$D_{n+1}=\delta$. On dispose donc d'un *cadre* $(a,b,a+\delta)$. Tant que $b\ge\delta$, deux
pas transforment $(a,b,a+\delta)$ en $(a+\delta,\,b-\delta,\,a+2\delta)$. Si l'on avait
$0<b<\delta$, le potentiel diminuerait strictement, ce qui est exclu. Le brin descendant
atteint donc exactement $0$, d'où $\delta\mid b$. Le cadre $(a',0,a'+\delta)$ produit ensuite
$\delta$ et le cadre $(0,\,a'+\delta,\,\delta)$. Le même argument donne
$\delta\mid a'+\delta$, donc $\delta\mid a$.

Les trois termes d'une fenêtre sont ainsi multiples de $\delta$. Comme
$z_n=z_{n+2}-z_{n+1}\mp z_{n+3}$, la divisibilité remonte jusqu'à $x$, $y$ et $w$. On obtient
$\delta\mid g=1$.

**4. La structure en blocs (théorème 1).** Avec $\delta=1$, la suite atteint un cadre
$(0,K,1)$ à une position $p$. Le bloc de paramètre $m$ s'écrit $0,m,1,m-1,\dots,m,0$, puis le
bloc suivant commence avec le paramètre $m+1$. Le bloc $j$ débute donc à la position
$q_j=p+2Kj+j^2$, contient la valeur $K+j$ en position $q_j+1$, et ne dépasse jamais $K+j$.
Pour $q_j+1\le n\le q_{j+1}$ et $j$ assez grand, on a donc $M(n)=K+j$. Ces bornes s'écrivent
$(K+j)^2\le n+C<(K+j+1)^2$ avec $C=K^2-p-1$, ce qui donne $M(n)=\lfloor\sqrt{n+C}\rfloor$.

**5. Pgcd quelconque (théorèmes 2 et 3).** Écrivons $x=gx'$, $y=gy'$ et $w=gw'$. La
récurrence est homogène, donc $z_n=g\,z'_n$ et $M(n)=g\,M'(n)$, où le triplet $(x',y',w')$
est primitif et sa suite non bornée. Le théorème 1 appliqué à $(x',y',w')$ donne le
théorème 2. Si $g\ge2$, prenons $t\equiv1\pmod g$ assez grand et $n=t^2-C$. La formule de
Cloitre donnerait $M(n)=t$, alors que $M(n)$ est un multiple de $g$ : c'est impossible. ∎

## Remarques

* Le cas $g=2$ de cet argument redonne le contre-exemple $(2,2,4)$.
* Pour $(1,2,2)$, on trouve $p=6$ et $K=4$, donc $C=16-6-1=9$. C'est la formule
  $M(n)=\lfloor\sqrt{n+9}\rfloor$ de l'OEIS.
* Vérification numérique indépendante : les 4 368 triplets primitifs non bornés à
  composantes inférieures à 21 suivent la formule jusqu'à $n=200\,000$, et 400 triplets
  aléatoires de pgcd compris entre 1 et 144 suivent $M(n)=g\,\lfloor\sqrt{n+C}\rfloor$.
* Je n'ai trouvé aucune démonstration antérieure publiée, que ce soit dans l'OEIS ou sur le
  web.
