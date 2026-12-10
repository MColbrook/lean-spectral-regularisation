module

public import SpectralRegularisation.Implementation.SourceGramInverseDataWork
public import SpectralRegularisation.Implementation.SourceInverseFactorTraceWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASourceGramLayout

def wideWords (n w : ℕ) : ℕ := 2*n*(w+w)
def rawStop (n w y u v anchor : ℕ) : ℕ :=
  NLAStructuredInverseArbitraryProgram.rawEnd n (w+w) (NLASourceGramLayout.gram n w y u v anchor)
    (generatorLeft n w y u v anchor) (generatorRight n w y u v anchor)
    (rightNodes n w y u v anchor) anchor
def leftProduct (n w y u v anchor : ℕ) : ℕ := rawStop n w y u v anchor
def rightProduct (n w y u v anchor : ℕ) : ℕ := leftProduct n w y u v anchor+wideWords n w
def negativeLeft (n w y u v anchor : ℕ) : ℕ := rightProduct n w y u v anchor+wideWords n w
def savedAdjointU (n w y u v anchor : ℕ) : ℕ := negativeLeft n w y u v anchor+wideWords n w
def negativeV (n w y u v anchor : ℕ) : ℕ := savedAdjointU n w y u v anchor+2*n*w
def zeroTable (n w y u v anchor : ℕ) : ℕ := negativeV n w y u v anchor+2*n*w
def paddedStack (n w y u v anchor : ℕ) : ℕ := zeroTable n w y u v anchor+2*n*w
def paddedLeft (n w y u v anchor : ℕ) : ℕ := paddedStack n w y u v anchor+wideWords n w
def paddedRight (n w y u v anchor : ℕ) : ℕ := paddedLeft n w y u v anchor+wideWords n w

/-- The previous call's workspace is dead. These actual sums protect its
live raw arrays; no proof-chosen maximum address is serialized or supplied. -/
def allocationArguments : List Assignment := [
  .add 9201 8014 8014,
  .add 9230 8026 8013,.add 9231 8023 9201,.add 9232 8024 9201,
  .add 9233 8017 8012,.add 9234 8005 8013,
  .add 9235 9230 9231,.add 9236 9235 9232,.add 9237 9236 9233,
  .add 9200 9237 9234,.add 9202 9200 8010,.add 9203 9202 9201,
  .add 9204 9203 9201,.add 9205 9204 9201,.add 9206 9205 8014,
  .add 9207 9206 8014,.add 9208 9207 8014,.add 9209 9208 9201,
  .add 9210 9209 9201]

theorem allocation_safe : NLANaturalIndexSSA.Safe allocationArguments := by decide

structure Caches (n w y u v anchor : ℕ) (s : MachineState) : Prop extends NLASourceGramAllocation.Caches n w y u v anchor s where
  wide_words : s.indices 9201=wideWords n w
  raw_stop : s.indices 9200=rawStop n w y u v anchor
  left_eq : s.indices 9202=leftProduct n w y u v anchor
  right_eq : s.indices 9203=rightProduct n w y u v anchor
  negative_left : s.indices 9204=negativeLeft n w y u v anchor
  saved_adjoint_u : s.indices 9205=savedAdjointU n w y u v anchor
  negative_v_eq : s.indices 9206=NLASourceRecoveryLayout.negativeV n w y u v anchor
  zero_table : s.indices 9207=zeroTable n w y u v anchor
  padded_stack : s.indices 9208=paddedStack n w y u v anchor
  padded_left : s.indices 9209=paddedLeft n w y u v anchor
  padded_right : s.indices 9210=paddedRight n w y u v anchor

theorem old_cache_transfer (n w y u v anchor : ℕ) {s t : MachineState}
    (h : NLASourceGramAllocation.Caches n w y u v anchor s)
    (hi : ∀ i, 8000 ≤ i → i ≤ 8050 → t.indices i=s.indices i) :
    NLASourceGramAllocation.Caches n w y u v anchor t := by
  exact ⟨⟨(hi 8000 (by decide) (by decide)).trans h.order,
    (hi 8001 (by decide) (by decide)).trans h.width,
    (hi 8002 (by decide) (by decide)).trans h.y_eq,
    (hi 8003 (by decide) (by decide)).trans h.u_eq,
    (hi 8004 (by decide) (by decide)).trans h.v_eq,
    (hi 8005 (by decide) (by decide)).trans h.anchor_eq⟩,
    (hi 8010 (by decide) (by decide)).trans h.zero,
    (hi 8011 (by decide) (by decide)).trans h.two,
    (hi 8012 (by decide) (by decide)).trans h.node_words,
    (hi 8013 (by decide) (by decide)).trans h.square_words,
    (hi 8014 (by decide) (by decide)).trans h.thin_words,
    (hi 8015 (by decide) (by decide)).trans h.base_eq,
    (hi 8016 (by decide) (by decide)).trans h.left_nodes,
    (hi 8017 (by decide) (by decide)).trans h.right_nodes,
    (hi 8018 (by decide) (by decide)).trans h.adjoint_y,
    (hi 8019 (by decide) (by decide)).trans h.adjoint_u,
    (hi 8020 (by decide) (by decide)).trans h.thin_product,
    (hi 8021 (by decide) (by decide)).trans h.negative_v,
    (hi 8022 (by decide) (by decide)).trans h.stacked_eq,
    (hi 8023 (by decide) (by decide)).trans h.generator_left,
    (hi 8024 (by decide) (by decide)).trans h.generator_right,
    (hi 8025 (by decide) (by decide)).trans h.negative_adjoint_v,
    (hi 8026 (by decide) (by decide)).trans h.gram_eq,
    (hi 8027 (by decide) (by decide)).trans h.doubled_width⟩

theorem raw_ends (n w y u v anchor : ℕ) :
    NLASourceGramLayout.gram n w y u v anchor+2*n*n ≤ rawStop n w y u v anchor ∧
    generatorLeft n w y u v anchor+wideWords n w ≤ rawStop n w y u v anchor ∧
    generatorRight n w y u v anchor+wideWords n w ≤ rawStop n w y u v anchor ∧
    rightNodes n w y u v anchor+2*n ≤ rawStop n w y u v anchor ∧
    anchor+2*n*n ≤ rawStop n w y u v anchor := by
  dsimp [rawStop,NLAStructuredInverseArbitraryProgram.rawEnd,wideWords]
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith
  constructor <;> omega

theorem raw_sources_before (n w y u v anchor : ℕ) :
    y+2*n*n ≤ rawStop n w y u v anchor ∧ u+2*n*w ≤ rawStop n w y u v anchor ∧
      v+2*w*n ≤ rawStop n w y u v anchor := by
  have hRaw := NLASourceGramLayout.raw_ends n w y u v anchor
  have hToGram : base n w y u v anchor ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,
      NLASourceGramLayout.negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    omega
  have hToStop := (Nat.le_add_right (NLASourceGramLayout.gram n w y u v anchor) (2*n*n)).trans (raw_ends n w y u v anchor).1
  refine ⟨hRaw.1.trans (hToGram.trans hToStop),hRaw.2.1.trans (hToGram.trans hToStop),?_⟩
  calc v+2*w*n=v+2*n*w := by ring
       _ ≤ _ := hRaw.2.2.1.trans (hToGram.trans hToStop)

end NLASourceRecoveryLayout
