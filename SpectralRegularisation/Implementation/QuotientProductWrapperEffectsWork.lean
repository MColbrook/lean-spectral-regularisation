module

public import SpectralRegularisation.Implementation.QuotientProductWrapperCachedWork
public import SpectralRegularisation.Implementation.QuotientProductWrapperGeometryWork
public import SpectralRegularisation.Implementation.QuotientProductWrapperKernelsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperEffects
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperCached NLAQuotientProductWrapperGeometry

structure Effect (P out : ℕ) (initial final : MachineState) : Prop where
 memory : ∀x,x<out ∨ workspaceEnd P out ≤ x → final.memory x=initial.memory x
 indices : ∀i,76200 ≤ i → final.indices i=initial.indices i
 reals : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem effect_refl (P out : ℕ) (s : MachineState) : Effect P out s s := by
 constructor <;> intros <;> rfl

theorem effect_trans (P out : ℕ) (s u f : MachineState)
    (hu : Effect P out s u) (hf : Effect P out u f) : Effect P out s f := by
 constructor
 · intro x hx
   exact (hf.memory x hx).trans (hu.memory x hx)
 · intro i hi
   exact (hf.indices i hi).trans (hu.indices i hi)
 · intro i hi
   exact (hf.reals i hi).trans (hu.reals i hi)

theorem effect_pc (P out pc : ℕ) (s f : MachineState) (he : Effect P out s f) :
    Effect P out s {f with pc:=pc} := by
 exact ⟨he.memory,he.indices,he.reals⟩

theorem prepared_effect (P out entry next : ℕ) (xs : List Assignment)
    (hd : ∀x∈xs,destination x<76200) (s : MachineState) :
    Effect P out s (prepared entry next xs s) := by
 constructor
 · intro x hx
   rw [prepared_memory]
 · intro i hi
   change (run xs {s with pc:=0}).indices i=s.indices i
   apply run_index_outside
   intro x hx
   have hh:=hd x hx
   omega
 · intro i hi
   rw [prepared_reals]

theorem cached_prepared (P a b out h N entry next : ℕ) (xs : List Assignment)
    (hx : LowAssignments xs) (s : MachineState) (hc : Cached P a b out h N s) :
    Cached P a b out h N (prepared entry next xs s) := by
 apply cached_transfer P a b out h N s _ hc
 intro i hi
 exact low_frame xs hx {s with pc:=0} i hi

theorem cached_pc (P a b out h N pc : ℕ) (s : MachineState)
    (hc : Cached P a b out h N s) : Cached P a b out h N {s with pc:=pc} := by
 exact cached_transfer P a b out h N s _ hc (by intros; rfl)

theorem core_pc (P a b out pc : ℕ) (s : MachineState)
    (hc : Core P a b out s) : Core P a b out {s with pc:=pc} := by
 exact core_transfer P a b out s _ hc (by intros; rfl)

theorem capacity_effect (P out : ℕ) (s f : MachineState)
    (hm : f.memory=s.memory) (hr : f.registers=s.registers)
    (hi : ∀i,76000 ≤ i → f.indices i=s.indices i) : Effect P out s f := by
 constructor
 · intro x hx
   rw [hm]
 · intro i hii
   exact hi i (by omega)
 · intro i hii
   rw [hr]

theorem pad_effect (P N source target out : ℕ) (p : Polynomial ℂ) (s f : MachineState)
    (ht : out ≤ target) (he : target+2*N ≤ workspaceEnd P out)
    (hr : NLAPolynomialPadCopy.PadCopyOutput N P source target p s f) :
    Effect P out s f := by
 constructor
 · exact frame_of_span out (workspaceEnd P out) target (target+2*N) s f ht he hr.memory
 · intro i hi
   exact hr.indices i (by omega)
 · intro i hi
   exact hr.registers i (by omega)

theorem dfs_effect (P N h arena a b out : ℕ) (s f : MachineState)
    (hN : N=2^h) (ha : arena=out+4*P+4*N) (hupper : N<2*P)
    (hr : NLAQuotientProductDFSRoot.Result h arena a b s f) :
    Effect P out s f := by
 constructor
 · apply frame_of_span out (workspaceEnd P out) arena (arena+512*2^h) s f
   · omega
   · have hh:=all_spans_inside P N out hupper
     rw [←hN]
     omega
   · exact hr.memoryFrame
 · intro i hi
   exact hr.indexFrame i (by omega)
 · exact hr.realFrame

theorem copy_effect (P out : ℕ) (s f : MachineState)
    (hm : ∀x,x<out ∨ out+2*(2*P) ≤ x → f.memory x=s.memory x)
    (hi : ∀i,7 ≤ i → f.indices i=s.indices i)
    (hr : ∀i,1 ≤ i → f.registers i=s.registers i) : Effect P out s f := by
 constructor
 · apply frame_of_span out (workspaceEnd P out) out (out+2*(2*P)) s f (by omega)
     (by unfold workspaceEnd;omega) hm
 · intro i hii
   exact hi i (by omega)
 · intro i hii
   exact hr i (by omega)

theorem prefix_recover (N P source : ℕ) (p : Polynomial ℂ) (memory : ℕ → ℝ)
    (hPN : P ≤ N) (hp : p.degree<(P:WithBot ℕ))
    (hw : ∀i,i<N → readComplex memory source i=p.coeff i) :
    NLAQuotientFFTCoefficientCodec.prefixPolynomial N (readComplex memory source)=p := by
 have hpoly : NLAQuotientFFTCoefficientCodec.prefixPolynomial N (readComplex memory source)=
     NLAQuotientFFTCoefficientCodec.prefixPolynomial N p.coeff := by
  unfold NLAQuotientFFTCoefficientCodec.prefixPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  rw [hw i (Finset.mem_range.mp hi)]
 rw [hpoly]
 apply NLAQuotientFFTCoefficientCodec.prefixPolynomial_recover
 exact lt_of_lt_of_le hp (by exact_mod_cast hPN)

end NLAQuotientProductWrapperEffects
