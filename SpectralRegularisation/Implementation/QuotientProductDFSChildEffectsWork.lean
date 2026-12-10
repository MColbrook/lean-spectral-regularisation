module

public import SpectralRegularisation.Implementation.QuotientProductDFSInvariantWork
public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork
public import SpectralRegularisation.Implementation.QuotientProductDFSFoldWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSChildEffects
open scoped BigOperators
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSCached NLAQuotientProductDFSData
open NLAQuotientProductDFSInvariant NLAQuotientProductDFSMemory
open NLAQuotientProductBFSShape NLAQuotientProductDFSLayout
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTInvariant
open NLAQuotientPolynomialPackingInvariant NLARootQuotientProductBridge

theorem child_prefix_frame (h arena a b S : ℕ) (initial final : MachineState)
    (hr : NodeResult (nextExponent h) (arena+256*2^h) a b S initial final) :
    ∀x, x<arena+256*2^h → final.memory x=initial.memory x := by
 intro x hx
 exact hr.memoryFrame x (Or.inl hx)

theorem child_parent_frame (h arena a b S : ℕ) (hh : 6 ≤ h)
    (initial final : MachineState)
    (hr : NodeResult (nextExponent h) (arena+256*2^h) a b S initial final) :
    ∀x, x<arena ∨ arena+512*2^h ≤ x → final.memory x=initial.memory x := by
 apply child_frame_lift h arena hh initial.memory final.memory
 intro x hx
 apply hr.memoryFrame
 simpa only [childArena,coefficientDim_eq] using hx

theorem row_prefix_polynomial (h arena q : ℕ) (left : Bool)
    (initial basis : MachineState) (hq : q<transformLength h)
    (hf : ∀x, x<arena+20*2^h → initial.memory x=basis.memory x) :
    prefixPolynomial (coefficientDim h)
      (readComplex initial.memory (NLAQuotientProductDFSSpectrumGeometry.target h arena left+
        2*q*coefficientDim h)) =
    prefixPolynomial (coefficientDim h) (fun i =>
      readComplex basis.memory (NLAQuotientProductDFSSpectrumGeometry.target h arena left)
        (q*coefficientDim h+i)) := by
 unfold prefixPolynomial
 apply Finset.sum_congr rfl
 intro i hi
 have hii : i<coefficientDim h:=Finset.mem_range.mp hi
 dsimp only
 have hp : NLAQuotientProductDFSSpectrumGeometry.target h arena left+
      2*(transformLength h*coefficientDim h) ≤ arena+20*2^h := by
  rw [transform_volume]
  cases left <;> simp [NLAQuotientProductDFSSpectrumGeometry.target] <;> omega
 have hread := readComplex_prefix (transformLength h*coefficientDim h)
  (NLAQuotientProductDFSSpectrumGeometry.target h arena left) (arena+20*2^h)
  initial.memory basis.memory hp hf (q*coefficientDim h+i)
  (row_index_lt _ _ q i hq hii)
 have heq : NLAQuotientProductDFSSpectrumGeometry.target h arena left+2*q*coefficientDim h=
     NLAQuotientProductDFSSpectrumGeometry.target h arena left+2*(q*coefficientDim h) := by ring
 rw [heq,readComplex_rebase,hread]

theorem child_product_values (h arena q S : ℕ) (hq : q<transformLength h)
    (initial final basis : MachineState)
    (hr : NodeResult (nextExponent h) (arena+256*2^h)
      (arena+4*2^h+2*q*coefficientDim h)
      (arena+12*2^h+2*q*coefficientDim h) S initial final)
    (hf : ∀x, x<arena+20*2^h → initial.memory x=basis.memory x) :
    ∀i, i<2*coefficientDim h →
      readComplex final.memory (arena+256*2^h) i=
      (prefixPolynomial (coefficientDim h) (fun j =>
        readComplex basis.memory (arena+4*2^h) (q*coefficientDim h+j)) *
       prefixPolynomial (coefficientDim h) (fun j =>
        readComplex basis.memory (arena+12*2^h) (q*coefficientDim h+j))).coeff i := by
 intro i hi
 have hv := hr.values i (by simpa [coefficientDim_eq] using hi)
 unfold nodeProduct NLAQuotientProductBaseData.inputProduct at hv
 rw [←coefficientDim_eq h] at hv
 have hl : prefixPolynomial (coefficientDim h)
      (readComplex initial.memory (arena+4*2^h+2*q*coefficientDim h)) =
     prefixPolynomial (coefficientDim h) (fun i =>
      readComplex basis.memory (arena+4*2^h) (q*coefficientDim h+i)) :=
  row_prefix_polynomial h arena q true initial basis hq hf
 have hrp : prefixPolynomial (coefficientDim h)
      (readComplex initial.memory (arena+12*2^h+2*q*coefficientDim h)) =
     prefixPolynomial (coefficientDim h) (fun i =>
      readComplex basis.memory (arena+12*2^h) (q*coefficientDim h+i)) :=
  row_prefix_polynomial h arena q false initial basis hq hf
 rw [hl,hrp] at hv
 exact hv

theorem earlier_row_before (D row q i : ℕ) (hr : row<q) (hi : i<D) :
    2*(row*D+i)+1<2*q*D := by
 have hb:=Nat.mul_le_mul_right D (Nat.succ_le_of_lt hr)
 have he : (row+1)*D=row*D+D := by ring
 rw [he] at hb
 nlinarith only [hb,hi]

theorem row_class_preserved (h arena q row : ℕ) (before after : MachineState)
    (hr : row<q)
    (hf : ∀x,x<arena+20*2^h+2*q*coefficientDim h ∨
      arena+20*2^h+2*q*coefficientDim h+2*coefficientDim h ≤ x →
      after.memory x=before.memory x) :
    coefficientClasses (coefficientDim h) (arena+20*2^h) after.memory row =
    coefficientClasses (coefficientDim h) (arena+20*2^h) before.memory row := by
 apply encoded_prefix_ext
 intro i hi
 have hb:=earlier_row_before (coefficientDim h) row q i hr hi
 apply readComplex_congr_at <;> apply hf <;> left <;> omega

theorem extend_invariant (h arena S q : ℕ) (initial basis before after : MachineState)
    (hr : RunInvariant h arena S initial basis q before)
    (hq : q<transformLength h) (hn : NodeData h arena S after)
    (hc : after.indices 73106=q+1)
    (hnew : coefficientClasses (coefficientDim h) (arena+20*2^h) after.memory q=
      rowProduct h arena basis.memory q)
    (hm : ∀x,x<arena+20*2^h+2*q*coefficientDim h ∨
      arena+20*2^h+2*q*coefficientDim h+2*coefficientDim h ≤ x →
      after.memory x=before.memory x)
    (hg : ∀i,73000 ≤ i → i<73100 → after.indices i=before.indices i)
    (hi : ∀i,74000 ≤ i → after.indices i=before.indices i)
    (hre : ∀i,32 ≤ i → after.registers i=before.registers i) :
    RunInvariant h arena S initial basis (q+1) after := by
 refine ⟨hn,hc,by omega,?_,?_,?_,?_,?_,?_⟩
 · intro x hx
   exact (hm x (Or.inl (by omega))).trans (hr.prefixFrame x hx)
 · intro row hrow
   by_cases heq : row=q
   · simpa [heq] using hnew
   · have hlt : row<q := by omega
     exact (row_class_preserved h arena q row before after hlt hm).trans (hr.values row hlt)
 · intro x hx
   have hrow:=product_row_before_child h arena q hq
   have hchild : arena+20*2^h+2*q*coefficientDim h+2*coefficientDim h ≤
       arena+512*2^h := by
    simpa only [productsBase,childArena,Nat.mul_assoc] using
      (le_trans hrow (by unfold childArena; omega : childArena (2^h) arena ≤ arena+512*2^h))
   have hout : x<arena+20*2^h+2*q*coefficientDim h ∨
       arena+20*2^h+2*q*coefficientDim h+2*coefficientDim h ≤ x := by omega
   exact (hm x hout).trans (hr.memoryFrame x hx)
 · intro i hil hir
   exact (hg i hil hir).trans (hr.globalFrame i hil hir)
 · intro i hii
   exact (hi i hii).trans (hr.indexFrame i hii)
 · intro i hii
   exact (hre i hii).trans (hr.realFrame i hii)

end NLAQuotientProductDFSChildEffects
