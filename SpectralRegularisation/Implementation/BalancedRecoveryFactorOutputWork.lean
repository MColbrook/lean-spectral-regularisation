module

public import SpectralRegularisation.Implementation.BalancedRecoveryTaggedBranchWork
public import SpectralRegularisation.Implementation.PolynomialCoefficientL1Work
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Shared physical and strict mathematical factor output. Core is a local
postcondition of a derived child execution, not an external runtime witness. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorOutput
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAPolynomialCoefficientL1 NLABalancedRecoveryTaggedBranch

def parentIndices : List ℕ := [33300,33301,33302,33303,33304,33305,33309,33310]

structure Core (m k bits tag psrc B : ℕ) (p q : ℂ[X]) (c : ℂ)
    (initial final : MachineState) : Prop where
  count : final.indices 0=k
  degree_arg : final.indices 32000=m
  factor_degree_arg : final.indices 32009=k
  bits_arg : final.indices 32010=bits
  original_arg : final.indices 33302=psrc
  cached_tag : final.indices 32039=tag
  inner_arg : final.indices 32040=final.indices 16
  outer_arg : final.indices 32041=final.indices 17
  inner_count : final.indices 32042=k+1
  outer_count : final.indices 32043=m-k+1
  frontier_arg : final.indices 32044=final.indices 18
  arena_arg : final.indices 32003=final.indices 18
  inner_monic : q.Monic
  inner_degree : q.natDegree=k
  outer_monic : (p /ₘ q).Monic
  outer_degree : (p /ₘ q).natDegree=m-k
  inner_words : ∀ i<k+1,readComplex final.memory (final.indices 16) i=q.coeff i
  outer_words : ∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ q).coeff i
  inner_roots : ∀ z,q.IsRoot z → ‖z‖<2
  outer_roots : ∀ z,(p /ₘ q).IsRoot z → ‖z‖<2
  residual : coeffNorm (p-q*(p /ₘ q))<(1/2:ℝ)^(bits+3)
  centre : (⟨final.registers 6100,final.registers 6101⟩:ℂ)=c
  memory_frame : ∀ x,x<B ∨ final.indices 18 ≤ x → final.memory x=initial.memory x
  parent_frame : ∀ i∈parentIndices,final.indices i=initial.indices i
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

structure Output (m k bits tag psrc B : ℕ) (p q : ℂ[X]) (c : ℂ)
    (initial final : MachineState) : Prop where
  core : Core m k bits tag psrc B p q c initial final
  source_arg : final.indices 32002=psrc
  tag_arg : final.indices 32011=tag

theorem finalize_selected (first second selected : Program) (m k bits tag psrc B ticks : ℕ)
    (p q : ℂ[X]) (c : ℂ) (s u : MachineState) (hpc : s.pc=0)
    (hSelect : (s.indices 32011=1 ∧ selected=first) ∨ (s.indices 32011=2 ∧ selected=second))
    (hRun : execute selected ticks (inputState s)=some u) (hHalt : Halted selected u)
    (C : Core m k bits tag psrc B p q c s u) :
    ∃ final,execute (choiceProgram first second) (ticks+8) s=some final ∧
      Halted (choiceProgram first second) final ∧ Output m k bits tag psrc B p q c s final := by
  obtain ⟨v,hVRun,hVHalt,hSource,hTag,hMem,hReal,hIdx⟩:=
    execute_selected first second selected s u ticks hpc hSelect hRun hHalt
  have idx (i : ℕ) (hi : i∉[32013,32002,32011]) : v.indices i=u.indices i := hIdx i hi
  have hCore : Core m k bits tag psrc B p q c s v := by
    refine {
      count := (idx 0 (by decide)).trans C.count
      degree_arg := (idx 32000 (by decide)).trans C.degree_arg
      factor_degree_arg := (idx 32009 (by decide)).trans C.factor_degree_arg
      bits_arg := (idx 32010 (by decide)).trans C.bits_arg
      original_arg := (idx 33302 (by decide)).trans C.original_arg
      cached_tag := (idx 32039 (by decide)).trans C.cached_tag
      inner_arg := ?_,outer_arg := ?_,inner_count := ?_,outer_count := ?_
      frontier_arg := ?_,arena_arg := ?_
      inner_monic := C.inner_monic,inner_degree := C.inner_degree
      outer_monic := C.outer_monic,outer_degree := C.outer_degree
      inner_words := ?_,outer_words := ?_
      inner_roots := C.inner_roots,outer_roots := C.outer_roots,residual := C.residual
      centre := ?_,memory_frame := ?_,parent_frame := ?_,index_frame := ?_,real_frame := ?_ }
    · rw [idx 32040 (by decide),idx 16 (by decide)];exact C.inner_arg
    · rw [idx 32041 (by decide),idx 17 (by decide)];exact C.outer_arg
    · exact (idx 32042 (by decide)).trans C.inner_count
    · exact (idx 32043 (by decide)).trans C.outer_count
    · rw [idx 32044 (by decide),idx 18 (by decide)];exact C.frontier_arg
    · rw [idx 32003 (by decide),idx 18 (by decide)];exact C.arena_arg
    · intro i hi;rw [hMem,idx 16 (by decide)];exact C.inner_words i hi
    · intro i hi;rw [hMem,idx 17 (by decide)];exact C.outer_words i hi
    · rw [hReal];exact C.centre
    · intro x hx;rw [hMem];apply C.memory_frame x
      simpa only [idx 18 (by decide)] using hx
    · intro i hi;rw [idx i (by
        simp [parentIndices] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      exact C.parent_frame i hi
    · intro i hi;rw [idx i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega)]
      exact C.index_frame i hi
    · intro i hi;rw [hReal];exact C.real_frame i hi
  refine ⟨v,?_,hVHalt,⟨hCore,hSource.trans C.original_arg,hTag.trans C.cached_tag⟩⟩
  rw [show ticks+8=4+ticks+1+3 by omega]
  exact hVRun

end NLABalancedRecoveryFactorOutput
end
