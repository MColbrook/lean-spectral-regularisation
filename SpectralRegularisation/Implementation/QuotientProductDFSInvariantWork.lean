module

public import SpectralRegularisation.Implementation.QuotientProductDFSPreparedSpectraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTInvariant
open NLAQuotientProductDFSSpectrumGeometry NLAQuotientProductDFSMemory

def rowProduct (h arena : ℕ) (memory : ℕ→ℝ) (row : ℕ) :=
 coefficientClasses (coefficientDim h) (arena+4*2^h) memory row *
 coefficientClasses (coefficientDim h) (arena+12*2^h) memory row

structure RunInvariant (h arena S : ℕ) (initial basis : MachineState) (q : ℕ) (s : MachineState) : Prop where
 node : NodeData h arena S s
 counter_eq : s.indices 73106=q
 counter_le : q ≤ transformLength h
 prefixFrame : ∀x,x<arena+20*2^h → s.memory x=basis.memory x
 values : ∀row,row<q →
  coefficientClasses (coefficientDim h) (arena+20*2^h) s.memory row=rowProduct h arena basis.memory row
 memoryFrame : ∀x,x<arena ∨ arena+512*2^h ≤ x → s.memory x=initial.memory x
 globalFrame : ∀i,73000 ≤ i → i<73100 → s.indices i=initial.indices i
 indexFrame : ∀i,74000 ≤ i → s.indices i=initial.indices i
 realFrame : ∀i,32 ≤ i → s.registers i=initial.registers i

theorem initial_invariant (h arena a b S : ℕ) (initial basis : MachineState)
    (hr : NLAQuotientProductDFSPreparedSpectra.Result h arena a b S initial basis) :
    RunInvariant h arena S initial basis 0 basis := by
 refine ⟨hr.node,hr.counter_eq,Nat.zero_le _,fun _ _=>rfl,?_,hr.memoryFrame,hr.globalFrame,
  hr.indexFrame,hr.realFrame⟩
 intro row hrow
 omega

theorem invariant_globals (hRoot arenaRoot aRoot bRoot h arena S q : ℕ)
    (initial basis s : MachineState) (hg : Globals hRoot arenaRoot aRoot bRoot initial)
    (hr : RunInvariant h arena S initial basis q s) : Globals hRoot arenaRoot aRoot bRoot s :=
 globals_transfer hRoot arenaRoot aRoot bRoot initial s hg hr.globalFrame

theorem spectrum_coefficients (h arena S q : ℕ) (initial basis s : MachineState)
    (hr : RunInvariant h arena S initial basis q s) (left : Bool)
    (row i : ℕ) (hrow : row<transformLength h) (hi : i<coefficientDim h) :
    readComplex s.memory (target h arena left) (row*coefficientDim h+i)=
      readComplex basis.memory (target h arena left) (row*coefficientDim h+i) := by
 have htarget : target h arena left+2*(transformLength h*coefficientDim h) ≤ arena+20*2^h := by
  rw [transform_volume h]
  cases left <;> simp [target] <;> omega
 exact readComplex_prefix (transformLength h*coefficientDim h) (target h arena left)
  (arena+20*2^h) s.memory basis.memory htarget hr.prefixFrame
   (row*coefficientDim h+i) (row_index_lt _ _ row i hrow hi)

theorem source_before_child (h arena q : ℕ) (left : Bool) (hq : q<transformLength h) :
    target h arena left+2*q*coefficientDim h+2*coefficientDim h ≤ arena+256*2^h := by
 have hrow:=Nat.mul_le_mul_right (2*coefficientDim h) (Nat.succ_le_of_lt hq)
 have hvol:=transform_volume h
 cases left <;> simp [target] <;> nlinarith only [hrow,hvol]

theorem stored_header_prefix (h arena S q : ℕ) (initial basis s child : MachineState)
    (hr : RunInvariant h arena S initial basis q s)
    (hm : child.memory=Function.update s.memory (arena+44*2^h) (q:ℝ)) :
    ∀x,x<arena+20*2^h → child.memory x=basis.memory x := by
 intro x hx
 rw [hm]
 have hne : x ≠ arena+44*2^h := by omega
 rw [Function.update_of_ne hne]
 exact hr.prefixFrame x hx

theorem stored_header_value (h arena q : ℕ) (s child : MachineState)
    (hm : child.memory=Function.update s.memory (arena+44*2^h) (q:ℝ)) :
    child.memory (arena+44*2^h)=(q:ℝ) := by
 rw [hm]
 simp

end NLAQuotientProductDFSInvariant
