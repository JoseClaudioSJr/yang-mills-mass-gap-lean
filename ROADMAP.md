# ROADMAP — fonte única da verdade do projeto

Atualizado em 02/12/2026. `main` em `ffb42cb`.

> **Regra permanente.** Um teorema formalizado não é a solução do problema físico ou matemático
> que o motivou. Nada aqui resolve o problema do Clay (existência de Yang–Mills quântica em 4D
> **e** lacuna de massa positiva, para todo grupo compacto simples).

## Legenda

| Cor | Significado |
|---|---|
| 🟢 Verde | Provado e validado; CI e auditoria de axiomas aprovadas |
| 🟡 Amarelo | Em construção ou aguardando validação |
| 🟠 Laranja | Lacuna matemática ainda não resolvida |
| ⚪ Cinza | Frente futura, ainda não iniciada |

"Auditoria de axiomas aprovada" significa: cada teorema listado em `scripts/Axioms.lean` depende
apenas de `propext`, `Classical.choice` e `Quot.sound` (sem `sorry`, sem `axiom`).

## Regras de trabalho

1. `main` só avança com autorização explícita do responsável pelo repositório e revisão.
2. Um responsável por item; ninguém altera branches de outra frente sem autorização.
3. Toda entrega traz enunciado, hipóteses explícitas e cor.
4. Nenhuma formalização Lean nova sem aprovação do revisor.
5. A quarentena é intocável: `g5c3-finite-decay`, `quarantine/*`, `backup/*`.
6. CI verde não equivale a demonstração matemática aprovada.

## Frentes

### G5 — SU(2) na rede, positividade, operador de transferência, acoplamento forte — 🟢

- **Objetivo:** teoria de Wilson SU(2) em volume finito; positividade por reflexão; operador de
  transferência; lacuna em volume finito; razão espectral uniforme em acoplamento forte.
- **Demonstrado:** cinemática SU(2) e Haar (G5-A/B); positividade por reflexão e operador de
  transferência autoadjunto (G5-C, G5-C2); estado fundamental e ponte "decaimento ⇒ razão
  espectral" (G5-C3, G5-C4); para `0 ≤ β ≤ 1/100` e todo `L`,
  `λ₁(L) ≤ 0,99·λ₀(L)` (`G5C5.strong_coupling_uniform_gap`).
- **Lean:** no `main` (PRs #1, #2, #3).
- **CI / axiomas:** aprovados no `main`.
- **Limites:** unidades da rede; acoplamento forte apenas; prefator de covariância depende de `L`;
  sem limite contínuo.
- **Próximo passo:** nenhum. Reserva ⚪: ampliar o intervalo de `β` por expansão em clusters.

### Camada axiomática (Wightman / Osterwalder–Schrader) — 🟢 no `main`, 🟡 em `g6-spectral`

- **No `main`:** `EnergyGap ⇔ MassGap` (`Equivalence.lean`); lacuna a partir do decaimento sobre
  um conjunto total (`Decay.lean`, `energyGap_of_decay`); `ClusteringToGap.lean`. Ver `README.md`.
- **Em `g6-spectral` (`bb84cd6`, build aprovado, não mesclado):** `FieldDecay.lean`. Prova, a
  partir dos axiomas W1, que os vetores de campo centrados `ψ_w − ⟨Ω, ψ_w⟩Ω` são totais em `Ω^⊥`
  (`dense_centeredWords`), e daí a lacuna se cada um decai com a mesma taxa
  (`energyGap_of_centered_field_decay`, `massGap_of_centered_field_decay`).
  **Conteúdo exclusivo, não presente no `main`**: elimina a hipótese de densidade de
  `energyGap_of_decay`. O decaimento continua sendo hipótese.
- **Decisão:** preservar o branch (3 commits exclusivos, 103 atrás do `main`, CI verde em 30/11).
  Revisão matemática (Claude, 02/12/2026): correto; compatível com o `main` atual (as definições de que
  depende não mudaram; sem colisão de nomes; conflitos só nas linhas acrescentadas de
  `YangMillsMassGap.lean` e `scripts/Axioms.lean`). A hipótese de decaimento equivale à lacuna;
  o ganho é eliminar a hipótese de densidade de `energyGap_of_decay` e `energyGap_of_lattice_decay`.
  Rebase e PR só com decisão do revisor.

### Frente A — G6, acoplamento fraco: controle de defeitos — 🟢 (auditoria concluída, sem bloqueio)

- **Responsável:** Claude.
- **Branch:** `g6-weak-field` @ `9c48703` (63 commits à frente do `main`).
  **PR #4 (draft), só para auditoria — não fazer merge.**
- **CI / axiomas:** aprovados na ponta do branch.

| Etapa | Demonstrado (Lean) | Cor |
|---|---|---|
| G6.1 | `plaqTerm = ¼‖U_p − 1‖²_F`; aproximação quadrática; gauge axial completo na caixa | 🟢 |
| G6.2 | concentração em volume finito; lei condicional de bloco e DLR; cota condicional de campo grande | 🟢 |
| Chessboard 1–4 | invariâncias; positividade por reflexão em toda direção; desigualdade chessboard; cota de uma plaqueta | 🟢 |
| G6.3 | `chess_step`; 5 grades (4 não bastam); órbitas exatas; chessboard 1D; chessboard conjunto numa grade | 🟢 |
| G6.4 | `μ_β(todas p ∈ S ruins)^5 ≤ q^{\|S\|}`, `q = e^{−βε²/8}/ν₁(B_ρ)^{64}` | 🟢 |
| P2 | grau ≤ 20; `≤ 80^m` animais; `μ_β(\|C(p)\| ≥ k) ≤ 80^{k−1} r^k`, `r = q^{1/5}` | 🟢 |
| P1 | `ν₁(B_ρ) ≥ ρ³/5100` (`0 < ρ ≤ 1`); limiares `βε² > 1536 log(1/ε) + 10752` (G6.4) e `+ 10952` (P2) | 🟢 |
| I1 | `μ_β(p ruim) ≤ q`; cauda do diâmetro `80^D r^{D+1}`; caixa limpa `≥ 1 − 6ℓ⁴q` | 🟢 |

- **Hipóteses fixas:** toro `(ℤ/L)^4`, `L = 2N`, `N` par, `N ≥ 2`; SU(2); volume finito;
  constantes independentes de `L`.
- **Limites:** estimativas clássicas (Peierls / chessboard) verificadas por máquina. Não dão
  decaimento de correlações, lacuna em acoplamento fraco nem limite contínuo.
- **Auditoria matemática independente (02/12/2026): sem bloqueio.** Conferidos: simetrias e
  positividade por reflexão; chessboard e cópias de células (contagem `N⁴`); cobertura por cinco
  grades; normalização de Peierls (`96N⁴` plaquetas, `64N⁴` links; a raiz `N⁴` leva `v^{−64N⁴}` a
  `v^{−64}`); cauda de aglomerados (grau 20, `20^k C_k ≤ 80^k`, sem independência escondida); bola de
  Haar `v ≥ ρ³/5100`; DLR e concentração em blocos; gauge axial e aproximação quadrática. Nenhuma
  correção pedida no `g6-weak-field`.
- **Ressalvas de escopo (devem continuar visíveis):**
  - `G6_ChessboardBound` (cota de uma plaqueta) vale para toros diádicos `L = 2^{k+1}`
    (hipótese `N = 2^k` no código);
  - Peierls global e cauda de aglomerados valem para `L = 2N`, `N` par, `N ≥ 2` (`L` múltiplo de 4):
    "uniforme em `L`" significa uniforme nessa família;
  - o gauge axial de G6.1 é construção em caixa aberta; não elimina holonomias globais do toro;
  - I1 quantifica ausência e tamanho de aglomerados de defeitos; não prova contração, mistura nem
    decaimento;
  - a concentração global de G6.2 tem normalização dependente do volume; a estimativa condicional
    em blocos exige exterior admissível e depende do tamanho do bloco.
- **Próximo passo:** PR #4 permanece draft, **sem merge**; o merge exige autorização explícita do
  responsável do repositório. Auditoria aprovada não resolve G6.5.

### I2 — critério condicional de tamanho finito — 🟠 (pausado)

- **Situação:** T_I2 e I2-A sem formalização. Lacunas reais: (A) estados híbridos na atualização
  sequencial; (B) lei do núcleo integrando a casca ≠ condicional na casca; (C) acoplamento
  mensurável no quociente de gauge.
- **Resultado de análise:** a escala em que os defeitos são controlados (`ℓ₀ ≲ e^{β/20}`) é,
  heuristicamente, muito menor que a escala exigida pela contração (`ℓ₀ ≳ ξ(β) ~ e^{3π²β/11}`).
  Isso é heurístico, não um teorema de impossibilidade.

### I2a — cota conjunta de blocos ruins — 🟡

- **Responsável:** revisor (derivação); Claude (Lean, se autorizado).
- **Derivado no papel:** `μ_β(∩_{x∈S} D_x) ≤ p_*^{|S|}`, `p_* = (Mr)^{1/(Γ+1)}` (se `Mr ≤ 1`);
  cauda de aglomerados de blocos `(4Δ)^{k−1} p_*^k`; lema do caminho
  `E[∏(a + (D−a)1_{D_x})] ≤ (a + (D−a)p_*)^n`.
- **Limite:** vale para a medida periódica (G6.4); não sob fronteiras condicionadas.
- **Próximo passo:** autorização do revisor para Lean (curto, reaproveita G6.4 e P2).

### I3a — regiões boas com aglomerados ruins localizados — 🟡 (pesquisa)

- **Responsável:** revisor.
- **Proteção obrigatória:** todo critério de mistura proposto deve falhar para U(1) em 4D com
  `β` grande (fase de Coulomb, sem lacuna); caso contrário está errado.

### Frente B — GPT

| Item | Situação | Cor |
|---|---|---|
| B1 — ferramentas abstratas | texto não recuperado | ⚪ |
| B2 — `PeierlsNotEnough` | **texto congelado em 02/12/2026** (PR #6, `front-b-gpt` @ `f902044`). Medida **artificial** gauge-invariante, com `Z = ±1` numa única fatia temporal: todas as plaquetas triviais e `Cov(P_x, P_y) = 1` para qualquer `N_t`, inclusive no toro de lado par da Frente A. **Não** é a medida de Wilson. Lean não iniciado (não autorizado). O contraexemplo físico U(1) (Guth 1980; Fröhlich–Spencer 1982) é investigação independente, não iniciada | 🟡 |
| B3.1.1–B3.1.5 — geometria, defeito, gauge, hierarquia pai/filhos, monotonia, densidade | **texto congelado em 02/12/2026** (PR #6). Lean não iniciado (não autorizado) | 🟡 |
| B3.1.6–B3.1.8 — cauda de bloco ruim `μ_β(Q ruim) ≤ C(6ℓ⁴, m)·r^m ≤ κ^m` | **congelamento condicional**: depende de `G6.bad_le_rP` (só no `g6-weak-field`, PR #4). Auditoria do PR #4 concluída sem bloqueio em 02/12/2026; **reavaliação de B3.1.6–B3.1.8 pendente de decisão do revisor** | 🟡 |
| B3.2 — lei efetiva | não iniciado; **bloqueado** até o revisor decidir sobre B3.1.6–B3.1.8 | ⚪ |
| B3.3 — defeitos em todas as escalas | não iniciado (há só a versão de uma escala, Frente A) | ⚪ |
| B3.4 — contração entre escalas | **lacuna central** | 🟠 |
| B3.5 — decaimento uniforme em `L` | depende de B3.4 | 🟠 |

- **Revisão independente (Claude, 02/12/2026):** três rodadas sobre o PR #6; nenhum erro matemático
  na versão final. Decisão do revisor: congelar B2 e B3.1.1–B3.1.5; B3.1.6–B3.1.8 condicionais ao PR #4.
- **Cor:** a legenda não tem cor para "texto congelado sem Lean"; por isso esses itens seguem 🟡
  (falta a validação por CI e auditoria de axiomas). Texto congelado não é teorema formalizado.
- **Próximo passo:** revisor decide sobre B3.1.6–B3.1.8 à luz da auditoria do PR #4.
  **B3.2 continua bloqueado até lá.**

#### Corolário de Peierls para blocos — 🟡 (aprovado condicionalmente; sem Lean)

Consequência no papel de `peierls_global` (que vale para **qualquer** conjunto `S` de plaquetas,
sem conexidade) e de B3.1.8. Com `n = 6ℓ⁴`, `θ = ε²/4`, `θ < η < 2`,
`m = ⌊n(η − θ)/2⌋ + 1` e `κ = 2e·r/(η − θ)` (sem reutilizar a letra `q`, já usada para `q_P`):

`μ_β(Q ruim) ≤ C(n, m)·r^m ≤ κ^m`, e, se `κ < 1`, `μ_β(Q ruim) ≤ exp(−3(η − θ) log(1/κ)·ℓ⁴)`.

Isso estabelece a tipicidade dos blocos bons, mas **não** implica mistura, decorrelação nem lacuna.

#### Referência de literatura para B3.4: Tomboulis (2007) × Ito–Seiler (2007–2008) — leitura, sem Lean

Tentativa publicada de atravessar a transição para SU(2) em 4D (confinamento para todo `β`), por
dizimações tipo Migdal–Kadanoff, interpolação exata `(α, t)` entre cotas superior e inferior da
função de partição, e razão `Z⁻/Z` com fluxo de vórtice de centro (arXiv:0707.2179). **Não aceita.**
Pontos em aberto apontados por Ito–Seiler (arXiv:0711.4930, 0803.3019; resposta de Tomboulis em
0712.2620): (i) existência do cruzamento `t*` com `α⁽ⁿ⁾(t*) = α⁺⁽ⁿ⁾(t*)` e dos `t_m` em cada passo;
(ii) `α` afastado de 1 uniformemente em `n` e no volume (duvidoso para `β` grande; o parâmetro
`r < 1` introduzido para isso pode levar o fluxo ao ponto fixo de acoplamento fraco); (iii)
continuação global do ramo implícito `t(λ)` (`Ψ_t ≠ 0` não basta); (iv) a desigualdade (5.15),
`A ≥ A⁺`, provada só em acoplamento forte. **Falha no teste U(1)**: segundo Ito–Seiler, o argumento
parece funcionar também para U(1), que tem transição de desconfinamento. Alvo preciso derivado:
uma versão de (i)–(ii) uniforme no volume, com constantes que distingam SU(2) de U(1).
Observação: o alvo de Tomboulis é confinamento (tensão de 't Hooft), não diretamente a lacuna.

#### Testes de fronteira obrigatórios para qualquer critério de mistura da Frente B

| Teste | Enunciado | Situação |
|---|---|---|
| U(1) | o critério deve falhar para U(1) em 4D com `β` grande (fase de Coulomb, sem lacuna; Guth 1980, Fröhlich–Spencer 1982), onde os defeitos também são pequenos | aprovado |
| `N_t` fixo | nenhum argumento baseado só em defeitos pequenos pode provar decaimento uniforme a zero de `⟨P_x P_y⟩` na medida de Wilson periódica (simétrica sob o centro, logo `⟨P_x⟩ = 0` e esse correlacionador é a covariância) com `N_t` fixo e `β` grande (fase desconfinada; Borgs–Seiler 1983). Não afeta o toro simétrico da Frente A | 🟡 proposto |

> **Regra da Frente B:** não confundir concentração de defeitos locais com controle infravermelho.

### Modelos reduzidos — mecanismo de geração de gap (nova categoria)

Laboratórios matemáticos de mecanismos isolados. **Não** são avanço em G5, G6 ou na lacuna de
Yang–Mills 4D.

#### `x²y²` — energia de ponto zero fecha os vales clássicos

- **Modelo:** `H = −∂ₓ² − ∂ᵧ² + x²y²` em `L²(ℝ²)`. Classicamente os eixos são vales de potencial
  nulo (escape ao infinito, espectro clássico contínuo); quanticamente o espectro é discreto, com
  gap positivo (B. Simon, *Ann. Phys.* 146 (1983) 209–220). O termo `x²y²` aparece em reduções de
  poucos graus de liberdade da mecânica de matrizes de Yang–Mills SU(2) (termo `[A_i, A_j]²`);
  em U(1) ele é zero. Passa nos testes T1 (U(1) sem gap) e T6 (sem massa na aproximação quadrática).
- **Mecanismo (desigualdade de formas):** para `x` fixo, `∫|f′|² + x²y²|f|² dy ≥ |x| ∫|f|² dy`;
  combinando as duas direções, `H ≥ −½Δ + (|x| + |y|)/2`.
- **Evidência numérica (GPT; conferida independentemente por Claude, 02/12/2026):** diferenças
  finitas com Dirichlet na caixa `[−L, L]²`. Com malha `h = 0,2 / 0,1 / 0,05` e `L = 8`:
  `E₀ = 1,10485 / 1,10738 / 1,10801`, gap `= 1,26280 / 1,26852 / 1,26994` (limite ≈ 1,270);
  gap idêntico para `L = 8` e `L = 12`. Modelo livre na mesma caixa: gap `3π²/256 ≈ 0,1157 → 0`.
  O primeiro excitado é um dubleto: setores (ímpar em `x`, par em `y`) e (par em `x`, ímpar em `y`),
  ligados pela troca `x ↔ y` (grupo de simetria gerado por `x ↦ −x`, `y ↦ −y`, `x ↔ y`); `E₃` é simples.
  Evidência numérica, não prova.
- **Lean (`ToyModel_X2Y2.lean`) — ⚪ proposto, aguardando autorização do revisor.** Escopo:
  (1) desigualdade transversal para funções de suporte compacto; (2) combinação 2D via Fubini;
  (3) cota inferior da forma quadrática e controle das caudas. Trabalhar com formas quadráticas,
  sem construir o operador autoadjunto. **Fora do escopo:** espectro discreto, compacidade de
  Rellich, gap espectral (infraestrutura ausente no Mathlib).
- **Limite:** 2 graus de liberdade. Até Yang–Mills 4D faltam infinitos modos, renormalização
  (soma divergente dos pontos zero) e volume infinito — a mesma muralha de B3.4 e G7.

### Bootstrap de positividade (Kazakov–Zheng; Guo–Li–Yang–Zhu) — viabilidade de certificado em Lean

Leitura de viabilidade (Claude, 02/12/2026) de arXiv:2203.11360 (SU(∞)), 2404.16925 (SU(2), finito)
e 2502.14421 (SU(3)). O método combina equações de laço (Schwinger–Dyson, exatas) com positividade
(hermitiana e por reflexão) e dá cotas para médias de laços pequenos (plaqueta) em `β` fixo.

| Critério | Situação |
|---|---|
| Tamanho (SU(2), 4D, Λ = 3) | ~212 mil variáveis livres; 40 blocos PSD de ~300×300 |
| Certificados | nenhum: MOSEK em ponto flutuante, sem certificado dual nem arredondamento racional |
| Código / dados 4D | não publicados (só um exemplo de modelo de uma matriz) |
| Positividade por reflexão | planos de sítio, de ligação e diagonais (`x = z`); a Frente A cobre só planos coordenados, no toro finito |
| Região intermediária | as cotas também se alargam ali (SU(3): superior boa para `λ < 1`, inferior para `λ > 2`) |

**Conclusão da leitura:** inviável hoje como formalização do certificado completo dos artigos.

#### Trilha 3 — Bootstrap verificável: tentativa numérica arquivada (02/12/2026)

Portão 0 (numérico, sem Lean, autorizado pelo revisor). Implementação direta SU(2): equações de laço
derivadas da invariância de Haar (12 testes de Monte Carlo em 2D/3D sem discrepância significativa —
evidência de sanidade, não prova), positividade hermitiana e reflexão por sítio (plano `x₁ = 0`).

- **Validação 2D:** os intervalos contêm o valor exato do toro finito em todos os casos testados
  (`β = 1, 2, 4`; laços até 10 e 12). Referência correta: `Z = Σ_j a_j(β)^{L²}` no toro; `I₂/I₁` é o
  valor em volume infinito (no toro 2×2, `β = 2`: `0,446145` contra `0,433127`).
- **4D, `β = 200/87`:** melhor intervalo `[0; 0,72]` (laços até 10; só hermitiana: `[0; 0,74]`), muito
  acima da largura máxima de 0,02 fixada para aprovação; a cota inferior fica em zero.
- **Compatibilidade com a Frente A:** a reflexão por ligação formalizada produz matrizes nulas na base
  de traços simples; a reflexão por sítio usada numericamente não está formalizada.
- **Limite do teste:** não alcançou o truncamento `Λ = 2` dos trabalhos de referência (laços até 16);
  não reproduz nem refuta a implementação eficiente de Kazakov–Zheng.

| Item | Decisão |
|---|---|
| T3.0 — implementação direta | arquivada (concluída) |
| T3.1 — verificador LDLᵀ (Portão 1) | não iniciado |
| T3.2 — bootstrap eficiente (bases adaptadas à simetria, hierarquia KZ) | futuro |
| T3.3 — certificado racional em Lean | futuro |

Arquivada como tentativa desfavorável, **sem conclusão contra o método geral de bootstrap**. Reabrir só
com estratégia numérica substancialmente melhor, não apenas mais memória ou tempo de processamento.

### Caminho até o enunciado do Clay

| Etapa | Cor |
|---|---|
| G6.5 — decaimento de correlações em acoplamento fraco (SU(2), rede) | 🟠 |
| G6.6 — lacuna do operador de transferência em acoplamento fraco | 🟠 |
| G7 — limite contínuo com renormalização | 🟠 |
| G8 — volume infinito e unicidade | 🟠 |
| G9 — reconstrução da teoria quântica | 🟠 |
| G10 — correspondência perturbativa / comportamento ultravioleta | ⚪ |
| G11 — todo grupo compacto simples | ⚪ |

## Branches (inventário de 02/12/2026)

| Branch | Situação | Decisão |
|---|---|---|
| `main` @ `ffb42cb` | G5 concluído | — |
| `g6-weak-field` @ `9c48703` | Frente A; PR #4 (draft) | auditoria concluída sem bloqueio; não fazer merge sem autorização |
| `g6-spectral` @ `bb84cd6` | conteúdo exclusivo (`FieldDecay.lean`) | revisado (correto); preservar; rebase e PR só com decisão do revisor |
| `roadmap` | este documento | PR #5 (draft) |
| `front-b-gpt` @ `f902044` | Frente B: `FRONT_B_GPT.md` (B2, B3.1), responsável GPT | PR #6 (draft); não fazer merge sem autorização |
| `g5-su2-finite` @ `018e6a1`, `g5-su2-from-setup-ci` @ `8fac135` | rascunhos G5-A de 30/11, superados por `G5A_SU2.lean` no `main` | **arquivados por registro, não apagados** |
| `g5-su2`, `g5-su2-c2-prep`, `g5-su2-d3-base`, `g5c2-insert`, `g5c2-transfer`, `g5c4-strong-coupling`, `g5c5-strong-coupling`, `setup-ci` | verificados: ancestrais do `main`, 0 commits exclusivos | **excluídos em 02/12/2026** (pelo responsável do repositório; conteúdo preservado no `main`) |
| `g5c3-finite-decay`, `quarantine/g5c3-four-commits-407f94e`, `backup/g5c3-finite-decay-tip-407f94e` | mesmo commit `407f94e` | **quarentena: intocável** |
