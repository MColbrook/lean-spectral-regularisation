module

public import SpectralRegularisation.Implementation.QuotientProductBaseCachedWork
public import SpectralRegularisation.Implementation.QuotientFFTBlockPackingWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTBlockPacking

def inputProduct (N a b : ℕ) (memory : ℕ→ℝ) : Polynomial ℂ :=
  prefixPolynomial N (readComplex memory a)*prefixPolynomial N (readComplex memory b)

def Outside (N output temp x : ℕ) : Prop :=
  (x<output ∨ output+4*N ≤ x) ∧ (x<temp ∨ temp+138*N ≤ x)

structure Window (N a b temp count : ℕ) (initial final : MachineState) : Prop where
  values : ∀i,i<count → readComplex final.memory temp i=(inputProduct N a b initial.memory).coeff i
  memoryFrame : ∀x,x<temp ∨ temp+138*N ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,71200 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,32 ≤ i → final.registers i=initial.registers i

structure Result (N a b output temp : ℕ) (initial final : MachineState) : Prop where
  metadata : final.indices 0=2*N ∧ final.indices 15=output ∧
    final.indices 16=temp+138*N ∧ final.indices 17=temp+138*N ∧ final.indices 18=temp+138*N
  values : ∀i,i<2*N → readComplex final.memory output i=(inputProduct N a b initial.memory).coeff i
  memoryFrame : ∀x,Outside N output temp x → final.memory x=initial.memory x
  indexFrame : ∀i,71200 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem last_coefficient_zero (N a b : ℕ) (memory : ℕ→ℝ) (hN : 0<N) :
    (inputProduct N a b memory).coeff (2*N-1)=0 := by
  apply prefix_product_last_zero N (readComplex memory a) (readComplex memory b) (2*N-1)
  omega

theorem zeroed_last_values (N temp : ℕ) (p : Polynomial ℂ) (before after : MachineState)
    (hN : 0<N) (hlast : p.coeff (2*N-1)=0)
    (hv : ∀i,i<2*N-1 → readComplex before.memory temp i=p.coeff i)
    (hz : ∀j,j<2 → after.memory (temp+(4*N-2)+j)=0)
    (hf : ∀x,x<temp+(4*N-2) ∨ temp+(4*N-2)+2 ≤ x → after.memory x=before.memory x) :
    ∀i,i<2*N → readComplex after.memory temp i=p.coeff i := by
  intro i hi
  by_cases hb : i<2*N-1
  · have hw : 2*i+1<4*N-2 := by omega
    apply Eq.trans ?_ (hv i hb)
    apply NLAQuotientPolynomialPackingInvariant.readComplex_congr_at
    · apply hf
      left;omega
    · apply hf
      left;omega
  · have heq : i=2*N-1 := by omega
    have hword : 2*i=4*N-2 := by omega
    rw [heq,hlast]
    apply Complex.ext
    · change after.memory (temp+2*(2*N-1))=0
      have hr:=hz 0 (by omega)
      simpa only [Nat.add_zero,←hword,heq] using hr
    · change after.memory (temp+2*(2*N-1)+1)=0
      have hr:=hz 1 (by omega)
      simpa only [←hword,heq] using hr

theorem zeroed_temp_frame (N temp : ℕ) (before after : MachineState) (hN : 0<N)
    (hf : ∀x,x<temp+(4*N-2) ∨ temp+(4*N-2)+2 ≤ x → after.memory x=before.memory x) :
    ∀x,x<temp ∨ temp+138*N ≤ x → after.memory x=before.memory x := by
  intro x hx
  apply hf
  rcases hx with hl|hr
  · left;omega
  · right;omega

theorem window_transfer (N a b temp count : ℕ) (initial s u : MachineState)
    (h : Window N a b temp count initial s) (hm : u.memory=s.memory)
    (hn : ∀i,71200 ≤ i → u.indices i=s.indices i)
    (hr : ∀i,32 ≤ i → u.registers i=s.registers i) : Window N a b temp count initial u := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [hm]
    exact h.values i hi
  · intro x hx
    exact (congrFun hm x).trans (h.memoryFrame x hx)
  · intro i hi
    exact (hn i hi).trans (h.indexFrame i hi)
  · intro i hi
    exact (hr i hi).trans (h.realFrame i hi)

end NLAQuotientProductBaseData
