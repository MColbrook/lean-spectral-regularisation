module

public import SpectralRegularisation.Implementation.RootBatchMomentReserveArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalPairScheduleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.MomentConstruction
def routeAtlasPorts:List Assignment:=[.literal 190345 0,.add 190521 190345 190345,.add 192407 190490 190345,
  .add 190522 190490 190345,.add 192408 192302 190345,.literal 192107 1,.add 192109 190302 192107,.add 190524 192109 190345]
def openTaylorArena:=sequenceProgram (program routeAtlasPorts) (program reserveMomentArena)
def atlasInitSafe(q:ℕ):Prop:=q∉[190345,190521,192407,190522,192408,192107,192109,190524,31,192100,192101,192104,192105,192106,192108]
instance(q:ℕ):Decidable (atlasInitSafe q):=inferInstanceAs (Decidable (_∉(_ : List ℕ)))
theorem open_taylor_arena(a:MachineState)(pc:a.pc=0):
    let k:=a.indices 190490
    let T:=a.indices 190302
    let q:=a.indices 192302
    let W:=(T+1)*k*q
    let D:=W+k+1
    ∃f,execute openTaylorArena 20 a=some f ∧ Halted openTaylorArena f ∧ f.indices 192100=a.indices 31 ∧
      f.indices 192101=D ∧ f.indices 192104=W ∧ f.indices 31=a.indices 31+2*D^2 ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=k ∧ f.indices 190524=T+1 ∧
      f.indices 192407=k ∧ f.indices 192408=q ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,atlasInitSafe i → f.indices i=a.indices i:=by
  intro k T q W D
  let b:MachineState:={run routeAtlasPorts a with pc:=0}
  obtain ⟨go,hb,_⟩:=program_correct routeAtlasPorts a pc
  have fields:b.indices 190345=0 ∧ b.indices 190521=0 ∧ b.indices 190522=k ∧ b.indices 190524=T+1 ∧
      b.indices 192407=k ∧ b.indices 192408=q ∧ b.indices 192109=T+1 ∧ b.indices 31=a.indices 31:=by
    simp [b,routeAtlasPorts,run,applyAssignment,destination,value,k,T,q]
  obtain ⟨lh,jr,dim,levels,sideK,sideQ,sideL,cap⟩:=fields
  obtain ⟨ex,hf,base,span,stride,front,mem,rr⟩:=reserve_moment_arena b rfl
  let out:=relocateState (program routeAtlasPorts).length (run reserveMomentArena b)
  have fr(i:ℕ)(safe:atlasInitSafe i):out.indices i=a.indices i:=by
    apply (reserve_moment_arena_index b i (by simp [atlasInitSafe] at safe;simp;tauto)).trans
    change (run routeAtlasPorts a).indices i=a.indices i
    apply run_index_outside
    intro ins present eq
    have all:routeAtlasPorts.all (fun ins=>decide (destination ins∈[190345,190521,192407,190522,192408,192107,192109,190524]))=true:=by decide +kernel
    have hit:=of_decide_eq_true ((List.all_eq_true.mp all) ins present)
    rw [←eq] at hit
    simp [atlasInitSafe] at safe;simp at hit;tauto
  have stable(i:ℕ)(apart:i∉[31,192100,192101,192104,192105,192106,192107,192108]):out.indices i=b.indices i:=reserve_moment_arena_index b i apart
  refine ⟨out,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hf,base.trans cap,?_,?_,?_,
    (stable _ (by decide)).trans lh,(stable _ (by decide)).trans jr,(stable _ (by decide)).trans dim,
    (stable _ (by decide)).trans levels,(stable _ (by decide)).trans sideK,(stable _ (by decide)).trans sideQ,
    mem.trans (run_memory _ _),rr.trans (run_reals _ _),fr⟩
  · change (run reserveMomentArena b).indices 192101=(T+1)*k*q+k+1
    rw [stride,sideL,sideK,sideQ]
  · change (run reserveMomentArena b).indices 192104=(T+1)*k*q
    rw [span,sideL,sideK,sideQ]
  · change (run reserveMomentArena b).indices 31=a.indices 31+2*((T+1)*k*q+k+1)^2
    rw [front,sideL,sideK,sideQ,cap]
end NLARootBatch.MomentGeometry
end
