module

public import SpectralRegularisation.Implementation.RootSeedKrylovBodyWork
public import SpectralRegularisation.Implementation.RootSeedKrylovWordBridgeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation

structure LoopData (initial s : MachineState) (j : ℕ) : Prop where
  cache : Cache initial s
  counter : s.indices 60006=j
  current : ∀i < initial.indices 0,
    NLAPolynomialDegree.readComplex s.memory (initial.indices 18) i=
      NLARootSeedKrylovWordBridge.powerWords (initial.indices 0) (initial.indices 15) initial.memory j i
  rows : ∀k < j, ∀i < initial.indices 0,
    NLAPolynomialDegree.readComplex s.memory (initial.indices 17) (initial.indices 0*k+i)=
      NLARootSeedKrylovWordBridge.powerWords (initial.indices 0) (initial.indices 15) initial.memory k i
  outside : ∀addr,
    (addr < initial.indices 17 ∨ initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ addr) →
    (addr < initial.indices 18 ∨ initial.indices 18+2*initial.indices 0 ≤ addr) →
    (addr < initial.indices 19 ∨ initial.indices 19+2*initial.indices 0 ≤ addr) →
    s.memory addr=initial.memory addr
  indices : ∀i, 60100 ≤ i → s.indices i=initial.indices i
  reals : ∀r, 10 ≤ r → s.registers r=initial.registers r

theorem LoopData.pc_transfer {initial s : MachineState} {j : ℕ} (h : LoopData initial s j) (pc : ℕ) :
    LoopData initial {s with pc:=pc} j :=
  ⟨h.cache.pc_transfer pc,h.counter,h.current,h.rows,h.outside,h.indices,h.reals⟩

theorem header_data {initial s : MachineState} (h : HeaderOutput initial s) : LoopData initial s 0 := by
  refine ⟨h.cache,h.counter,?_,?_,?_,h.indices,h.reals⟩
  · simpa only [NLARootSeedKrylovWordBridge.powerWords] using h.words
  · intro k hk
    omega
  · intro addr hW hX hY
    exact h.outside addr hX

theorem BodyOutput.read_before {initial s f : MachineState} {j : ℕ} (h : BodyOutput initial s f j)
    (source count : ℕ)
    (hT : source+2*count ≤ initial.indices 17+2*(initial.indices 0*j))
    (hX : source+2*count ≤ initial.indices 18) (hY : source+2*count ≤ initial.indices 19)
    (i : ℕ) (hi : i < count) :
    NLAPolynomialDegree.readComplex f.memory source i=
      NLAPolynomialDegree.readComplex s.memory source i := by
  have hf : ∀addr, addr < source+2*count → f.memory addr=s.memory addr := by
    intro addr ha
    exact h.outside addr (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h0 : source+2*i < source+2*count := by omega
  have h1 : source+2*i+1 < source+2*count := by omega
  simp only [NLAPolynomialDegree.readComplex,hf _ h0,hf _ h1]

theorem BodyOutput.previous {initial s f : MachineState} {j : ℕ} (h : BodyOutput initial s f j)
    (hL : Layout initial) (hj : j < initial.indices 0) (k : ℕ) (hk : k < j)
    (i : ℕ) (hi : i < initial.indices 0) :
    NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (initial.indices 0*k+i)=
      NLAPolynomialDegree.readComplex s.memory (initial.indices 17) (initial.indices 0*k+i) := by
  have hEnd:=hL.row_end j hj
  have hY:=hL.xy
  have hFlat : initial.indices 0*k+i < initial.indices 0*j := by
    calc
      _ < (initial.indices 0*k+initial.indices 0) := Nat.add_lt_add_left hi _
      _=initial.indices 0*(k+1) := by ring
      _≤ initial.indices 0*j := Nat.mul_le_mul_left _ (by omega)
  exact h.read_before (initial.indices 17) (initial.indices 0*j) (by omega) (by omega) (by omega) _ hFlat

theorem LoopData.h_words {initial s : MachineState} {j : ℕ} (h : LoopData initial s j)
    (hL : Layout initial) (i : ℕ) (hi : i < initial.indices 0*initial.indices 0) :
    NLAPolynomialDegree.readComplex s.memory (initial.indices 15) i=
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) i := by
  have hH:=hL.h_before_w
  have hW:=hL.wx
  have hX:=hL.xy
  have hf : ∀addr, addr < initial.indices 15+2*(initial.indices 0*initial.indices 0) →
      s.memory addr=initial.memory addr := by
    intro addr ha
    exact h.outside addr (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h0 : initial.indices 15+2*i < initial.indices 15+2*(initial.indices 0*initial.indices 0) := by omega
  have h1 : initial.indices 15+2*i+1 < initial.indices 15+2*(initial.indices 0*initial.indices 0) := by omega
  simp only [NLAPolynomialDegree.readComplex,hf _ h0,hf _ h1]

theorem loop_data_next {initial s f : MachineState} {j : ℕ} (h : LoopData initial s j)
    (hL : Layout initial) (hj : j < initial.indices 0) (ho : BodyOutput initial s f j) :
    LoopData initial f (j+1) := by
  refine ⟨ho.cache,ho.counter,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ho.current i hi]
    simp only [NLAOrdinaryRectangularProductWords.entryValue,Nat.mul_one,Nat.add_zero,
      NLARootSeedKrylovWordBridge.powerWords]
    change (∑k ∈ Finset.range (initial.indices 0),
      NLAPolynomialDegree.readComplex s.memory (initial.indices 15) (i*initial.indices 0+k)*
      NLAPolynomialDegree.readComplex s.memory (initial.indices 18) k)=
      ∑k ∈ Finset.range (initial.indices 0),
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) (i*initial.indices 0+k)*
      NLARootSeedKrylovWordBridge.powerWords (initial.indices 0) (initial.indices 15) initial.memory j k
    apply Finset.sum_congr rfl
    intro k hk
    have hkN:=Finset.mem_range.mp hk
    rw [h.h_words hL _ (flat_index_lt _ i k hi hkN),h.current k hkN]
  · intro k hk i hi
    by_cases hkj : k=j
    · subst k
      exact (ho.row i hi).trans (h.current i hi)
    · have hkj' : k < j:=by omega
      exact (ho.previous hL hj k hkj' i hi).trans (h.rows k hkj' i hi)
  · intro addr hW hX hY
    have hContained : initial.indices 17+2*(initial.indices 0*j)+2*initial.indices 0 ≤
        initial.indices 17+2*(initial.indices 0*initial.indices 0) := by
      calc
        _=initial.indices 17+2*(initial.indices 0*(j+1)) :=by ring
        _≤ _:=Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) _
    have hT : addr < initial.indices 17+2*(initial.indices 0*j) ∨
        initial.indices 17+2*(initial.indices 0*j)+2*initial.indices 0 ≤ addr := by omega
    exact (ho.outside addr hT hX hY).trans (h.outside addr hW hX hY)
  · intro i hi
    exact (ho.indices i hi).trans (h.indices i hi)
  · intro r hr
    exact (ho.reals r hr).trans (h.reals r hr)

end NLARootSeedKrylovMachine
end
