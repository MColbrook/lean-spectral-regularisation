module

public import SpectralRegularisation.Implementation.RootBatchFormedOriginalRowsWork
public import SpectralRegularisation.Implementation.RootBatchWholeGroupContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def transformChanged : List ℕ:=[132704,132711,132712,132755,132756,132757]
def allowedTransformIndex (d : Option ℕ) : Bool:=match d with
  | none=>true
  | some i=>decide (i<132700 ∨ i∈transformChanged)

theorem thin_transform_frame (left : Bool) {a f : MachineState} {t : ℕ} (ex : execute (groupTransform left) t a=some f) :
    (∀ k,132700≤k → k∉transformChanged → f.indices k=a.indices k) ∧ ∀ k,132700≤k → f.registers k=a.registers k := by
  constructor
  · intro i hi ne
    have bound : (groupTransform left).all (fun I=>allowedTransformIndex I.indexDestination)=true:=by cases left <;> decide +kernel
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr;intro I hm;have ip:=(List.all_eq_true.mp bound) I hm
    apply decide_eq_true
    cases h : I.indexDestination with
    | none=>simp [h]
    | some k=>
      have b : k<132700 ∨ k∈transformChanged:=by simpa only [h,allowedTransformIndex,decide_eq_true_eq] using ip
      simp only [h,ne_eq,Option.some.injEq];intro eq;subst k;rcases b with small|member
      · omega
      · exact ne member
  · apply execute_keeps_large_reals _ _ _ _ _ _ ex;cases left <;> unfold programRealWritesBelow <;> decide +kernel

structure PendingThin (a : MachineState) (N b rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : Prop where
  parameters : GroupPrecision a N b rows w
  entries : ∀ p i,i<rows → ∀ j,j<w → |mat p i j|≤1
  cs : ∀ p,a.indices (columnPort p)+w≤a.indices 31
  bs : ∀ p,a.indices (biasPort p)+rows≤a.indices 31
  resident : ∀ p,Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (mat p i j) (groupMesh b))
    (a.indices (columnPort p)) (a.indices (biasPort p)) a.memory

theorem scene_after_thin {a f : MachineState} {t N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (left : Bool) (h : PendingThin a N b rows w mat) (small : w≤a.indices 143000)
    (run : execute (groupTransform left) t a=some f)
    (base : f.indices 132711=a.indices 31) (imag : f.indices 132712=a.indices 31+1) (step : f.indices 132704=2)
    (top : f.indices 31=a.indices 31+2*a.indices 143000)
    (words : ∀ k<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (f.indices 132711) k=transformedCoeff a left k)
    (old : ∀ x,x<a.indices 31 → f.memory x=a.memory x)
    (bounds : ∀ k<w,‖transformedCoeff a left k‖≤16*(N:ℝ)*groupScale b) :
    ComplexGroup f N b rows w mat := by
  obtain ⟨ix,regs⟩:=thin_transform_frame left run
  have height : f.indices 132701=a.indices 132701:=ix _ (by decide) (by decide)
  have prec : GroupPrecision f N b rows w:=
    ⟨(ix 132700 (by decide) (by decide)).trans h.parameters.count,height.trans h.parameters.height,(ix 132702 (by decide) (by decide)).trans h.parameters.bits,
      (regs 132730 (by decide)).trans h.parameters.mesh,(regs 132731 (by decide)).trans h.parameters.limit,(regs 132732 (by decide)).trans h.parameters.radix,
      (regs 132733 (by decide)).trans h.parameters.place,h.parameters.positive,h.parameters.small,h.parameters.budget⟩
  have cc (p : Bool) : f.indices (columnPort p)=a.indices (columnPort p):=by apply ix <;> cases p <;> decide
  have bb (p : Bool) : f.indices (biasPort p)=a.indices (biasPort p):=by apply ix <;> cases p <;> decide
  refine ⟨prec,h.entries,?_,?_,?_,?_,?_⟩
  · intro p k hk
    have eq : splitInput f k=transformedCoeff a left k:=(contiguous_split_input f k (by omega) step).trans (words k (hk.trans_le small))
    have cap : ‖splitInput f k‖≤16*(N:ℝ)*groupScale b:=eq ▸ bounds k hk
    cases p
    · exact (Complex.abs_re_le_norm _).trans cap
    · exact (Complex.abs_im_le_norm _).trans cap
  · intro p k hk;cases p <;> simp [vectorPort,base,imag,step,top] <;> omega
  · intro p;rw [cc,top];exact (h.cs p).trans (by omega)
  · intro p;rw [bb,top];exact (h.bs p).trans (by omega)
  · intro p;rw [cc,bb];exact (h.resident p).transport _ (h.cs p) (h.bs p) old
end NLARootBatch.Packed
end
