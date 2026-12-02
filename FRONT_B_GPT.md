# Frente B — B2 e B3.1 (versão revista)

> Rascunho para revisão matemática. Nenhuma declaração Lean nova. Não altera main, G5,
> g6-weak-field, g6-spectral ou roadmap. B2 e B3.1 continuam amarelos.

# B2 — PeierlsNotEnough

Considere $\Lambda=\mathbb Z/N_t\mathbb Z\times(\mathbb Z/L_s\mathbb Z)^3$, com $N_t\geq1$.
Tome $g_x\in SU(2)$ independentes com Haar normalizada e, independentemente, uma variável
central $Z\in\{-1,+1\}$ equiprovável.

Ponha $Z$ em uma única fatia temporal:

$$
V_0(t,\mathbf x)=
\begin{cases}
ZI_2,&t=0,\\
I_2,&t\neq0,
\end{cases}
\qquad V_j(t,\mathbf x)=I_2\quad(j=1,2,3).
$$

Defina $U_\mu(x)=g_xV_\mu(x)g_{x+\widehat\mu}^{-1}$ e seja $\mu_{\mathrm{art}}$ a lei de U.

Para qualquer transformação de gauge fixa h, a configuração transformada é obtida trocando
$g_x$ por $h_xg_x$. A invariância à esquerda de Haar preserva a lei conjunta; portanto

$$
(h\cdot)_*\mu_{\mathrm{art}}=\mu_{\mathrm{art}}.
$$

A configuração V é plana. Nas plaquetas temporais-espaciais da fatia t=0, os links temporais
contribuem $Z$ e $Z^{-1}$; como $Z$ é central e $Z^2=I_2$, o produto é I. Nas outras plaquetas todos
os links relevantes são I. Logo, em todo o suporte da medida,

$$
U_p=I_2,\qquad d_p(U)=1-\frac12\operatorname{Re}\operatorname{Tr}(U_p)=0.
$$

Assim, para $\theta>0$ e todo conjunto não vazio $S$,
$\mu_{\mathrm{art}}(d_p\geq\theta\ \forall p\in S)=0$.

Defina a linha de Polyakov

$$
P_{\mathbf x}(U)=\frac12\operatorname{Tr}
\left(\prod_{t=0}^{N_t-1}U_0(t,\mathbf x)\right).
$$

Os fatores g telescopam e Z aparece uma única vez:

$$
\prod_{t=0}^{N_t-1}U_0(t,\mathbf x)
=g_{(0,\mathbf x)}(ZI_2)g_{(N_t,\mathbf x)}^{-1}
=ZI_2.
$$

Portanto $P_{\mathbf x}=Z$ para todo N_t, par ou ímpar, e para quaisquer x,y,

$$
\mathbb E[P_{\mathbf x}]=0,\quad
\mathbb E[P_{\mathbf x}P_{\mathbf y}]=1,\quad
\operatorname{Cov}(P_{\mathbf x},P_{\mathbf y})=1.
$$

A simetria da lei de Z realiza a simetria de centro que troca o sinal da linha de Polyakov.
O exemplo mostra que controle de defeitos locais, isoladamente, não implica mistura. Não é
a medida de Gibbs de Wilson, não é contraexemplo físico para Wilson SU(2), não prova ausência
de lacuna de massa e não substitui a investigação física U(1).

# B3.1 — hierarquia multiescala e tipicidade

## B3.1.1 Geometria

Fixe $\Lambda_L=(\mathbb Z/L\mathbb Z)^4$. L é o lado do toro. Tome $L_0\geq2$ inteiro
e $J\geq0$ com $L_0^J\mid L$. Defina $\ell_j=L_0^j$, para $j=0,\ldots,J$.
Nas hipóteses da Frente A também escrevemos $L=2N$, N par e $N\geq2$; N não é o lado
do bloco.

Uma plaqueta é $p=(x;\mu,\nu)$, $1\leq\mu<\nu\leq4$. Para Q subconjunto de sítios, defina

$$
\mathcal P(Q)=\{(x;\mu,\nu):x\in Q,\ 1\leq\mu<\nu\leq4\}.
$$

Plaquetas são contadas pelo sítio-base; os links podem alcançar a fronteira. Q é apenas
subconjunto do toro, sem condição de contorno própria.

## B3.1.2 Defeito e gauge

$$
U_{\mu\nu}(x)=
U_\mu(x)U_\nu(x+\widehat\mu)
U_\mu(x+\widehat\nu)^{-1}U_\nu(x)^{-1}.
$$

A transformação $U_\mu^g(x)=g(x)U_\mu(x)g(x+\widehat\mu)^{-1}$ implica

$$
U_{\mu\nu}^g(x)=g(x)U_{\mu\nu}(x)g(x)^{-1}.
$$

Defina

$$
d_p(U)=1-\frac12\operatorname{Re}\operatorname{Tr}(U_p)
=\frac14\|U_p-I_2\|_F^2.
$$

A igualdade é formalizada em G6.1 como **plaqTerm_eq_fro2**. Assim
$d_p(U^g)=d_p(U)$ e $0\leq d_p(U)\leq2$. Ponha $\theta=\varepsilon^2/4$;
plaqueta ruim significa $d_p\geq\theta$.

## B3.1.3 Defeito médio

Para Q não vazio,

$$
D(Q;U)=\frac1{|\mathcal P(Q)|}\sum_{p\in\mathcal P(Q)}d_p(U)
=\frac1{6|Q|}\sum_{p\in\mathcal P(Q)}d_p(U).
$$

Logo $D(Q;U^g)=D(Q;U)$. Fixe $\theta<\eta<2$; Q é ruim se $D(Q;U)\geq\eta$.

## B3.1.4 Partições hierárquicas

Ponha $\mathcal I_j=\{0,\ldots,L/\ell_j-1\}^4$ e, para $k\in\mathcal I_j$,

$$
Q_j(k)=\{\ell_jk+y\pmod L:y\in\{0,\ldots,\ell_j-1\}^4\}.
$$

Defina $\mathcal Q_j=\{Q_j(k):k\in\mathcal I_j\}$. Em cada escala, os blocos particionam
$\Lambda_L$ e $|\mathcal Q_j|=(L/\ell_j)^4$. Cada bloco tem $6\ell_j^4$ plaquetas baseadas.

Se $j<J$, os filhos de $Q_{j+1}(k)$ são os blocos $Q_j(L_0k+a)$, para
$a\in\{0,\ldots,L_0-1\}^4$. São $L_0^4$ blocos disjuntos e sua união é exatamente o pai.
Como as plaquetas são contadas pelo sítio-base, as plaquetas do pai se particionam sem termo
de fronteira. Portanto

$$
D(Q_{j+1}(k);U)=L_0^{-4}
\sum_{a\in\{0,\ldots,L_0-1\}^4}D(Q_j(L_0k+a);U).
\tag{B3.1-parent}
$$

O máximo dos defeitos médios dos filhos é maior ou igual à média. Assim

$$
D(Q_{j+1}(k);U)\geq\eta
\Longrightarrow
\exists a:\ D(Q_j(L_0k+a);U)\geq\eta.
\tag{B3.1-monotone}
$$

## B3.1.5 Blocos ruins e densidade

Defina

$$
\mathcal B_j(U)=\{Q\in\mathcal Q_j:D(Q;U)\geq\eta\},
\qquad
\operatorname{dens}_j(U)=\frac{|\mathcal B_j(U)|}{|\mathcal Q_j|}.
$$

Usamos dens para a densidade; $\\rho$ fica reservado ao raio da bola de Haar $B_\rho$.
A monotonia é determinística e não afirma independência dos filhos.

## B3.1.6 Cota de Peierls formalizada

Ponha

$$
q_P=\frac{\exp(-\beta\varepsilon^2/8)}{\nu_1(B_\rho)^{64}},
\qquad r=q_P^{1/5}.
$$

Sob as hipóteses da Frente A ($L=2N$, N par, $N\geq2$, $\beta\geq0$, $\rho>0$,
$384\rho^2\leq\varepsilon^2/8$ e $q_P\leq1$), está formalizada em
g6-weak-field/YangMillsMassGap/G6_ClusterTail.lean a declaração
**YangMillsMassGap.G6.bad_le_rP**:

$$
\mu_\beta(d_p(U)\geq\theta\ \text{para todo }p\in S)\leq r^{|S|}.
\tag{B3.1-P}
$$

Ela vale para todo conjunto finito S de plaquetas, sem conexidade. **Atenção:** a declaração
está no branch g6-weak-field, associado ao PR #4 ainda em auditoria matemática; não está em
main.

## B3.1.7 Número mínimo de plaquetas ruins

Fixe Q=Q_j(k) e escreva $n=6\ell_j^4$. Defina
$K=|\{p\in\mathcal P(Q):d_p(U)\geq\theta\}|$. Se Q é ruim,

$$
\sum_{p\in\mathcal P(Q)}d_p(U)\geq n\eta.
$$

Nas n-K plaquetas boas temos $d_p<\theta$; nas K ruins, $d_p\leq2$. Portanto

$$
\sum_{p\in\mathcal P(Q)}d_p(U)
\leq(n-K)\theta+2K=n\theta+(2-\theta)K.
$$

Logo

$$
K\geq\frac{n(\eta-\theta)}{2-\theta}
>\frac{n(\eta-\theta)}2,
$$

com desigualdade estrita porque $\\theta>0$. Defina

$$
m=\left\lfloor\frac{n(\eta-\theta)}2\right\rfloor+1.
$$

Como K é inteiro, Q ruim implica $K\geq m$.

## B3.1.8 Cauda de bloco ruim

Se Q é ruim, existem pelo menos m plaquetas ruins em Q. União sobre subconjuntos S
com $|S|=m$ e aplicação de (B3.1-P) dão

$$
\mu_\beta(D(Q;U)\geq\eta)
\leq \binom{n}{m}r^m.
$$

Como $\binom{n}{m}\leq(en/m)^m$ e $m>n(\eta-\theta)/2$, defina
$\kappa=2er/(\eta-\theta)$. Então

$$
\mu_\beta(D(Q;U)\geq\eta)
\leq \binom{6\ell_j^4}{m}r^m\leq\kappa^m.
$$

Se $\kappa<1$, como $m>3(\eta-\theta)\ell_j^4$,

$$
\mu_\beta(D(Q;U)\geq\eta)
\leq
\exp\left(-3(\eta-\theta)\log(1/\kappa)\ell_j^4\right).
$$

A cota é uniforme no bloco e em L. Pela invariância por translação e linearidade da
expectativa, a mesma cota vale para $\mathbb E[\operatorname{dens}_j(U)]$; isso não é
concentração da própria densidade.

## B3.1.9 Fronteira do resultado

B3.1 fornece partições hierárquicas, identidade pai/filhos, invariância de gauge, monotonia,
densidade e cauda de bloco. Não fornece independência de filhos, lei efetiva sob condicionamento
de fronteira, acoplamento de condições de contorno, contração entre escalas, mistura,
decaimento de correlações ou lacuna espectral. A monotonia apenas propaga a existência de
algum filho ruim; não é contração.

B3.2 permanece fechado até o revisor congelar B2 e B3.1. B3.4 (contração) e B3.5
(decaimento uniforme em L) continuam lacunas laranjas.

| Item | Estado |
|---|---|
| B2 | 🟡 aguardando revisão |
| B3.1 | 🟡 aguardando revisão |
| Lean novo de B2/B3.1 | ⚪ não iniciado |
| B3.2 | ⚪ não iniciado |
| B3.4 / B3.5 | 🟠 lacunas matemáticas |
