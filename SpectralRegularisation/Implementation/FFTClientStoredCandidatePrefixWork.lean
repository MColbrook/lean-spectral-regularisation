module

/- Attributed actual stored-vector consumer port of StoredCandidatePrefixWork; original
strict source SHA256 0b0d7bd485c0fd112c6a76772232d1c2b51a416b1b0c7099c5a0aed70fff6968.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateTransposeStageWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateDenseStageWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidatePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientStoredCandidateCalls
variable {q R : ℕ}

def Prefix (cutoff : ℕ) (a b : MachineState) : Prop := ∀x,x<cutoff → b.memory x=a.memory x

theorem prefix_refl (cutoff : ℕ) (a : MachineState) : Prefix cutoff a a := fun _ _=>rfl

theorem prefix_trans (cutoff : ℕ) (a b c : MachineState)
    (hab : Prefix cutoff a b) (hbc : Prefix cutoff b c) : Prefix cutoff a c :=
  fun x hx=>(hbc x hx).trans (hab x hx)

theorem prefix_mono (small large : ℕ) (a b : MachineState)
    (h : Prefix large a b) (hs : small ≤ large) : Prefix small a b :=
  fun x hx=>h x (hx.trans_le hs)

theorem complex_prefix (cutoff base count : ℕ) (a b : MachineState)
    (h : Prefix cutoff a b) (hb : base+2*count ≤ cutoff) (i : ℕ) (hi : i<count) :
    readComplex b.memory base i=readComplex a.memory base i := by
  have ht:=Nat.mul_le_mul_left 2 (Nat.succ_le_iff.mpr hi)
  have h0 : base+2*i<cutoff := by omega
  have h1 : base+2*i+1<cutoff := by omega
  simp only [readComplex,h (base+2*i) h0,h (base+2*i+1) h1]

theorem row_index_lt (rows cols i j : ℕ) (hi : i<rows) (hj : j<cols) :
    i*cols+j<rows*cols := by
  have h:=Nat.mul_le_mul_right cols (Nat.succ_le_iff.mpr hi)
  nlinarith

theorem injective_prefix (cutoff base count : ℕ) (a b : MachineState)
    (h : Prefix cutoff a b) (hb : base+2*count ≤ cutoff)
    (hinj : Set.InjOn (readComplex a.memory base) (↑(Finset.range count))) :
    Set.InjOn (readComplex b.memory base) (↑(Finset.range count)) := by
  intro i hi j hj hij
  apply hinj hi hj
  have ei:=complex_prefix cutoff base count a b h hb i (by simpa using hi)
  have ej:=complex_prefix cutoff base count a b h hb j (by simpa using hj)
  exact ei.symm.trans (hij.trans ej)

theorem apart_prefix (cutoff aBase bBase count : ℕ) (a b : MachineState)
    (h : Prefix cutoff a b) (ha : aBase+2*count ≤ cutoff) (hb : bBase+2*count ≤ cutoff)
    (hApart : ∀i j : Fin count,readComplex a.memory aBase i.val≠readComplex a.memory bBase j.val) :
    ∀i j : Fin count,readComplex b.memory aBase i.val≠readComplex b.memory bBase j.val := by
  intro i j he
  apply hApart i j
  have ei:=complex_prefix cutoff aBase count a b h ha i.val i.isLt
  have ej:=complex_prefix cutoff bBase count a b h hb j.val j.isLt
  exact ei.symm.trans (he.trans ej)

theorem prepared_prefix (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next cutoff : ℕ) (xs : List NLANaturalIndexCode.Assignment) (a : MachineState) :
    Prefix cutoff a (prepared K scheme b next xs a) := by
  intro x hx
  exact congrFun (prepared_memory K scheme b next xs a) x

theorem transpose_prefix (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next rows cols source output ticks : ℕ) (a b : MachineState)
    (h : NLAFFTClientStoredCandidateTransposeStage.Output K scheme next rows cols source output ticks a b) :
    Prefix output a b := fun x hx=>h.memory x (Or.inl hx)

theorem dense_prefix (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next n width rhsCount aBase bBase U V RHS output base ticks : ℕ) (a b : MachineState)
    (h : NLAFFTClientStoredCandidateDenseStage.Output K scheme next n width rhsCount aBase bBase U V RHS output base ticks a b)
    (hout : output ≤ base) : Prefix output a b := by
  intro x hx
  exact h.post.memory x (hx.trans_le hout) (Or.inl hx)

end NLAFFTClientStoredCandidatePrefix
