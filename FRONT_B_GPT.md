# Frente B — restauração de B2 e B3.1 (rascunho do GPT)

Data: 02/12/2026

> **Estado desta entrega:** documentação matemática para revisão. Não contém Lean, não altera
> \`main\`, não altera os branches G5, não altera \`g6-weak-field\`, \`g6-spectral\` ou \`roadmap\`,
> e não pede merge. B2 e B3.1 continuam amarelos até revisão e congelamento explícitos.

## Nota sobre a restauração

O texto-fonte anterior de B3.1 não está preservado no branch \`main\`, no branch \`roadmap\` nem
nos arquivos recuperáveis desta tarefa. Por isso, o texto abaixo é uma **reconstrução matemática
completa**, feita a partir do contrato e das fórmulas-resumo que permaneceram em \`ROADMAP.md\`;
não afirmo que seja uma recuperação literal, palavra por palavra, do texto perdido.

Foram incorporadas as três correções registradas pelo revisor:

1. \(L\) é o lado do toro; \(\ell\) é o lado do bloco. \(N\) só aparece quando se usa a
   convenção de G6 \(L=2N\).
2. O limiar local é \(\theta=\varepsilon^2/4\), e uma plaqueta é ruim quando
   \(d_p\geq\theta\), não quando \(d_p>\theta\).
3. Um bloco é um **subconjunto do toro**. Não se impõe uma condição periódica própria dentro
   do bloco, nem se chama o bloco de “cubo periódico”.

---

# B2 — \`PeierlsNotEnough\`

## B2.1. O que se quer refutar

A afirmação a ser refutada é uma implicação lógica demasiado forte:

\[
\text{cotas de Peierls para defeitos locais}
\quad\Longrightarrow\quad
\text{mistura ou decaimento de correlações de observáveis não locais}.
\]

As cotas de Peierls controlam eventos em que muitas plaquetas têm defeito. Elas não controlam,
por si sós, graus de liberdade globais que não são detectados pela curvatura local — em
particular, holonomias ao longo de ciclos não contráteis do toro.

O contraexemplo abaixo é deliberadamente **artificial**. Ele demonstra a insuficiência lógica
de uma hipótese formulada apenas em termos de defeitos locais. **Não** é a medida de Gibbs de
Wilson e **não** afirma que a medida de Wilson SU(2) tenha esse comportamento.

## B2.2. Construção da medida artificial

Considere o toro finito

\[
\Lambda=\mathbb Z/N_t\mathbb Z\times(\mathbb Z/L_s\mathbb Z)^3,
\]

com \(N_t\) ímpar. Em cada sítio \(x\in\Lambda\), tome \(g_x\in SU(2)\) independentes,
distribuídos segundo a medida de Haar normalizada. Tome também, independentemente dos \(g_x\),
uma variável central

\[
Z\in\{-1,+1\},\qquad
\mathbb P(Z=1)=\mathbb P(Z=-1)=\tfrac12.
\]

Defina uma configuração de referência \(V\) por

\[
V_0(x)=Z\,I_2,\qquad V_j(x)=I_2\quad (j=1,2,3),
\]

e a configuração aleatória

\[
U_\mu(x)=g_x\,V_\mu(x)\,g_{x+\hat\mu}^{-1}.
\]

Seja \(\mu_{\mathrm{art}}\) a lei de \(U\), isto é, a imagem da lei conjunta de
\((Z,(g_x)_{x\in\Lambda})\) por essa aplicação.

### Gauge-invariância da própria medida

Para qualquer transformação de gauge fixa \(h:\Lambda\to SU(2)\), a transformação de \(U\)
é obtida substituindo \(g_x\) por \(g'_x=h_xg_x\). Pela invariância à esquerda da medida de
Haar, a família \((g'_x)_x\) continua independente e Haar, e continua independente de \(Z\).
Logo

\[
(h\cdot)_*\mu_{\mathrm{art}}=\mu_{\mathrm{art}}.
\]

Portanto, **a própria medida** \(\mu_{\mathrm{art}}\) é gauge-invariante; não se está afirmando
apenas que alguns eventos escolhidos têm probabilidades gauge-invariantes.

## B2.3. Todos os defeitos de plaqueta são nulos

A configuração \(V\) é plana: o produto de links em qualquer plaqueta é \(I_2\). A transformação
de gauge apenas conjuga a holonomia da plaqueta. Assim, para toda configuração no suporte de
\(\mu_{\mathrm{art}}\),

\[
U_p=I_2,\qquad
d_p(U):=1-\tfrac12\operatorname{Re}\operatorname{Tr}(U_p)=0.
\]

Em particular, para todo \(\theta>0\), toda plaqueta é boa. Para qualquer conjunto finito
\(S\) de plaquetas,

\[
\mu_{\mathrm{art}}\bigl(d_p\geq\theta\ \text{para todo }p\in S\bigr)=0
\quad\text{se }S\ne\varnothing.
\]

Logo a medida satisfaz, trivialmente, qualquer cota superior de tipo Peierls para esses eventos,
inclusive cotas exponenciais arbitrariamente fortes.

## B2.4. As linhas de Polyakov continuam perfeitamente correlacionadas

Para uma posição espacial \(\mathbf x\), defina a linha de Polyakov normalizada

\[
P_{\mathbf x}(U)=\frac12\operatorname{Tr}
\left(\prod_{t=0}^{N_t-1}U_0(t,\mathbf x)\right).
\]

O produto telescopa:

\[
\prod_{t=0}^{N_t-1}U_0(t,\mathbf x)
=Z^{N_t}g_{(0,\mathbf x)}g_{(N_t,\mathbf x)}^{-1}
=Z^{N_t}I_2.
\]

Como \(N_t\) é ímpar,

\[
P_{\mathbf x}(U)=Z.
\]

Consequentemente, para quaisquer posições espaciais \(\mathbf x,\mathbf y\),

\[
\mathbb E_{\mu_{\mathrm{art}}}[P_{\mathbf x}]=0,\qquad
\mathbb E_{\mu_{\mathrm{art}}}[P_{\mathbf x}P_{\mathbf y}]=1,
\]

e, portanto,

\[
\operatorname{Cov}_{\mu_{\mathrm{art}}}(P_{\mathbf x},P_{\mathbf y})=1.
\]

A covariância não decai com a distância, embora todos os defeitos locais de plaqueta sejam
identicamente nulos.

## B2.5. Conclusão e fronteira lógica

O exemplo estabelece apenas:

\[
\boxed{\text{controle de defeitos locais, isoladamente, não implica mistura de observáveis
não locais.}}
\]

A razão é concreta: os plaquetes veem a curvatura local, mas não detectam o grau de liberdade
global \(Z\), que fixa a holonomia temporal.

**O que o exemplo não estabelece:**

- não é a medida de Gibbs de Wilson
  \(d\mu_\beta\propto e^{-S_\beta(U)}\,dU\);
- não é um contraexemplo físico para a teoria de Wilson SU(2);
- não prova ausência de lacuna de massa na medida de Wilson;
- não substitui a investigação separada do caso físico U(1).

Assim, B2 justifica a exigência de um ingrediente adicional de controle infravermelho, mas não
identifica nem prova qual deve ser esse ingrediente. O item continua **amarelo** até revisão
independente e, depois, eventual formalização Lean autorizada.

---

# B3.1 — dicionário multiescala e tipicidade de blocos

## B3.1.1. Geometria e convenções

Fixe um toro finito de lado \(L\),

\[
\Lambda_L=(\mathbb Z/L\mathbb Z)^4.
\]

O símbolo \(L\) sempre denota o lado do toro. Um bloco de lado \(\ell\) terá
\(1\leq\ell\leq L\). Quando forem usadas as hipóteses específicas de G6, escreveremos
\(L=2N\), com \(N\) par e \(N\geq2\); \(N\) não é o lado do bloco.

Uma plaqueta é representada por \(p=(x;i,j)\), com \(x\in\Lambda_L\) e
\(1\leq i<j\leq4\). Para um subconjunto \(Q\subseteq\Lambda_L\), definimos as plaquetas
**baseadas em \(Q\)** por

\[
\mathcal P(Q)=
\{(x;i,j):x\in Q,\ 1\leq i<j\leq4\}.
\]

Uma plaqueta é contada quando seu sítio-base pertence a \(Q\); seus links podem alcançar a
fronteira do bloco. Essa convenção fixa a contagem usada abaixo.

Para \(x\in\Lambda_L\), defina o bloco como o subconjunto

\[
Q_\ell(x)=
\left\{x+y\pmod L:
y\in\{0,\ldots,\ell-1\}^4\right\}
\subseteq\Lambda_L.
\]

Não se atribui ao bloco uma nova condição de contorno periódica. Em particular, mesmo quando
\(Q_\ell(x)\) atravessa a escolha de representante da fronteira do toro, ele continua sendo
apenas um subconjunto de \(\Lambda_L\). Com a convenção de plaquetas baseadas no bloco,

\[
\mathcal P_\ell(x):=\mathcal P(Q_\ell(x)),\qquad
|\mathcal P_\ell(x)|=6\ell^4=:n_\ell.
\]

## B3.1.2. Defeito local

Para uma configuração de gauge \(U\) e uma plaqueta \(p\), ponha

\[
d_p(U):=1-\frac12\operatorname{Re}\operatorname{Tr}(U_p)
       =\frac14\|U_p-I_2\|_F^2.
\]

A igualdade é a identidade exata da normalização SU(2) já usada em G6.1
(\`plaqTerm_eq_fro2\`). Em particular,

\[
0\leq d_p(U)\leq2.
\]

Fixe \(\varepsilon>0\) e use, sem trocar a convenção,

\[
\theta:=\frac{\varepsilon^2}{4}.
\]

A plaqueta \(p\) é **ruim** quando

\[
d_p(U)\geq\theta,
\]

e **boa** quando \(d_p(U)<\theta\). Assim, “ruim” inclui a igualdade no limiar.

## B3.1.3. Defeito médio de um bloco

Para \(Q=Q_\ell(x)\), defina

\[
D_\ell(x;U):=
\frac{1}{n_\ell}\sum_{p\in\mathcal P_\ell(x)}d_p(U)
=
\frac{1}{6\ell^4}
\sum_{p\in\mathcal P_\ell(x)}d_p(U).
\]

Então \(0\leq D_\ell(x;U)\leq2\). Fixe um limiar de bloco \(\eta\) com

\[
\theta<\eta<2.
\]

O bloco \(Q_\ell(x)\) é:

- **bom** se \(D_\ell(x;U)<\eta\);
- **ruim** se \(D_\ell(x;U)\geq\eta\).

O limiar \(\eta\) é um limiar para a média do bloco; não substitui nem altera o limiar local
\(\theta\).

## B3.1.4. Várias escalas

Escolha qualquer família finita de escalas
\(\mathcal L=\{\ell_0,\ldots,\ell_J\}\subseteq\{1,\ldots,L\}\). Para cada escala \(\ell_j\),
os objetos \(Q_{\ell_j}(x)\), \(\mathcal P_{\ell_j}(x)\), \(n_{\ell_j}\),
\(D_{\ell_j}(x;U)\) e os rótulos bom/ruim são os definidos acima.

Nesta etapa não se impõe uma razão fixa entre escalas, nem se afirma que uma escala controla
a seguinte. Uma regra como \(\ell_{j+1}=b\ell_j\), se necessária, terá de ser escolhida e
justificada numa etapa posterior. B3.1 é o dicionário de objetos, não um teorema de contração
entre escalas.

## B3.1.5. Hipótese probabilística que vem de G6.4

Para a aplicação à medida de Wilson de G6, escreva

\[
q_P=
\frac{e^{-\beta\varepsilon^2/8}}
     {\nu_1(B_\rho)^{64}},
\qquad
r:=q_P^{1/5}.
\]

Assuma as hipóteses do teorema \`peierls_global\`: toro com \(L=2N\), \(N\) par,
\(N\geq2\), \(\beta\geq0\), \(\rho>0\),
\(384\rho^2\leq\varepsilon^2/8\) e \(q_P\leq1\).
O resultado de G6.4 dá, para todo conjunto finito \(S\) de plaquetas,

\[
\mu_\beta\left(d_p(U)\geq\theta\ \text{para todo }p\in S\right)
\leq r^{|S|}.
\tag{B3.1-P}
\]

A desigualdade vale para qualquer \(S\), sem hipótese de conexidade. A constante \(r\) é a
raiz quinta de \(q_P\); não se deve chamar \(r\) de \(q_P\), nem reutilizar \(q\) para a
constante de blocos.

## B3.1.6. Quantos defeitos locais são necessários para um bloco ruim?

Fixe \(\ell\), \(x\), e escreva \(n=6\ell^4\). Seja

\[
K_\ell(x;U)=
\left|\{p\in\mathcal P_\ell(x):d_p(U)\geq\theta\}\right|
\]

o número de plaquetas localmente ruins no bloco. Se o bloco é ruim, então

\[
\sum_{p\in\mathcal P_\ell(x)}d_p(U)\geq n\eta.
\]

Por outro lado, nas \(n-K_\ell\) plaquetas boas temos \(d_p<\theta\), e nas
\(K_\ell\) ruins temos \(d_p\leq2\). Portanto,

\[
\sum_{p\in\mathcal P_\ell(x)}d_p(U)
\leq (n-K_\ell)\theta+2K_\ell
\leq n\theta+2K_\ell.
\]

Segue que

\[
K_\ell(x;U)>\frac{n(\eta-\theta)}{2}.
\]

Em particular, com

\[
m:=\left\lfloor\frac{n(\eta-\theta)}{2}\right\rfloor+1,
\]

temos a inclusão de eventos

\[
\{D_\ell(x;U)\geq\eta\}
\subseteq
\{K_\ell(x;U)\geq m\}.
\tag{B3.1-count}
\]

Como \(0<\eta-\theta<2\), vale \(1\leq m\leq n\).

## B3.1.7. Cauda de bloco ruim

A partir de (B3.1-count), se um bloco é ruim existem pelo menos \(m\) plaquetas ruins nele.
Tomando a união sobre todos os subconjuntos \(S\subseteq\mathcal P_\ell(x)\) com \(|S|=m\),
e aplicando (B3.1-P), obtemos

\[
\begin{aligned}
\mu_\beta(D_\ell(x;U)\geq\eta)
&\leq
\sum_{\substack{S\subseteq\mathcal P_\ell(x)\\|S|=m}}
\mu_\beta(d_p(U)\geq\theta\ \forall p\in S)\\
&\leq {n\choose m}r^m.
\end{aligned}
\tag{B3.1.7a}
\]

Usando \({n\choose m}\leq(en/m)^m\) e
\(m>n(\eta-\theta)/2\), segue

\[
{n\choose m}r^m
\leq
\left(\frac{enr}{m}\right)^m
\leq
\left(\frac{2e\,r}{\eta-\theta}\right)^m.
\]

Defina, sem confundir com \(q_P\),

\[
\kappa:=\frac{2e\,r}{\eta-\theta}.
\]

Então

\[
\boxed{
\mu_\beta(D_\ell(x;U)\geq\eta)
\leq {6\ell^4\choose m}r^m
\leq\kappa^m.
}
\tag{B3.1.7b}
\]

Se \(\kappa<1\), como \(m>3(\eta-\theta)\ell^4\), obtemos a forma exponencial

\[
\boxed{
\mu_\beta(D_\ell(x;U)\geq\eta)
\leq
\exp\!\left(
-3(\eta-\theta)\log(1/\kappa)\,\ell^4
\right).
}
\tag{B3.1.7c}
\]

As estimativas são uniformes no ponto \(x\) e, sob as hipóteses uniformes de G6.4,
uniformes no lado do toro \(L\).

## B3.1.8. Alcance exato do resultado

O resultado acima prova tipicidade de blocos bons, desde que \(\kappa<1\). Ele não prova:

- independência ou quase-independência de blocos;
- uma lei efetiva para variáveis de bloco;
- estabilidade da lei sob condicionamento em fronteiras;
- contração de uma atualização entre escalas;
- mistura uniforme, decaimento de correlações ou lacuna espectral.

A desigualdade é uma cota de probabilidade **não condicionada** para um bloco. Ela não é uma
cota de Dobrushin, não é um acoplamento entre condições de fronteira e não fornece um
coeficiente de contração.

**Portanto, B3.1 fecha apenas as definições e a consequência de tipicidade de bloco.**
B3.2 (lei efetiva) não deve ser iniciado antes de o revisor congelar B2 e B3.1. B3.4 e B3.5
continuam lacunas matemáticas laranjas.

---

## Registro de status proposto

| Item | Entrega neste arquivo | Estado após esta entrega |
|---|---|---|
| B2 — \`PeierlsNotEnough\` | Medida artificial explicitamente gauge-invariante; defeitos nulos; covariância de Polyakov igual a 1; fronteira com a medida de Wilson | 🟡 aguardando revisão independente |
| B3.1 — definições multiescala | Notação \(L/\ell\), blocos como subconjuntos do toro, limiar \(d_p\geq\theta\), média de bloco e cauda de bloco | 🟡 aguardando revisão independente |
| Lean | Nenhuma declaração nova | não iniciado, conforme regra de aprovação prévia |
| B3.2 | Não iniciado | ⚪ |

**Perguntas específicas para o revisor:** conferir a construção de B2 (especialmente gauge-invariância
da lei e telescopagem da linha de Polyakov); conferir a inclusão (B3.1-count), a aplicação de
Peierls para subconjuntos arbitrários e as constantes \(m\), \(\kappa\) e o expoente
\(3(\eta-\theta)\). Qualquer divergência de notação ou hipótese deve ser corrigida antes de
formalização Lean.
