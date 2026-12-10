module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
open scoped BigOperators
def doubleSpatialRadix:Program:=[.add 190368 190368 190368 1,.halt]
def advanceSpatialLevel:=sequenceProgram (program countSpatialLevel) doubleSpatialRadix
def spatialNextState (s:MachineState):MachineState:=
  let a:=run countSpatialLevel {s with pc:=0}
  relocateState (program countSpatialLevel).length
    {a with pc:=1,registers:=Function.update a.registers 190368 (a.registers 190368+a.registers 190368)}
def indexedSpatialRow (cell:Program):=sequenceProgram (Scan.code 190521 190522 cell) advanceSpatialLevel
def indexedSpatialSweep (cell:Program):=Scan.code 190345 190524 (indexedSpatialRow cell)
theorem advance_spatial_level (s:MachineState):
    execute advanceSpatialLevel 5 {s with pc:=0}=some (spatialNextState s) ∧ Halted advanceSpatialLevel (spatialNextState s) ∧
    (spatialNextState s).indices 190521=0 ∧ (spatialNextState s).indices 190345=s.indices 190345+1 ∧
    (spatialNextState s).registers 190368=2*s.registers 190368 ∧ (spatialNextState s).memory=s.memory ∧
    (∀ i,i∉[190521,190529,190345] → (spatialNextState s).indices i=s.indices i) ∧
    (∀ i,i≠190368 → (spatialNextState s).registers i=s.registers i):=by
  let a:=run countSpatialLevel {s with pc:=0}
  obtain ⟨ex,hh,_⟩:=program_correct countSpatialLevel {s with pc:=0} rfl
  have wr:execute doubleSpatialRadix 1 {a with pc:=0}=some
      {a with pc:=1,registers:=Function.update a.registers 190368 (a.registers 190368+a.registers 190368)}:=by
    simp [doubleSpatialRadix,execute,step]
  have halt:Halted doubleSpatialRadix {a with pc:=1,registers:=Function.update a.registers 190368 (a.registers 190368+a.registers 190368)}:=rfl
  have data:=count_spatial_level {s with pc:=0}
  refine ⟨execute_sequence _ _ _ _ _ _ _ ex hh wr,halted_sequence _ _ _ halt,data.1,data.2.1,?_,
    run_memory _ _,?_,?_⟩
  · simp [spatialNextState,relocateState,run_reals,two_mul]
  · intro i hi;change (run countSpatialLevel {s with pc:=0}).indices i=s.indices i
    apply run_index_outside;intro z hz eq;have outside:i∉countSpatialLevel.map destination:=by simpa [countSpatialLevel,destination] using hi
    exact outside (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  · intro i hi;simp [spatialNextState,relocateState,Function.update_of_ne hi,run_reals]
theorem run_indexed_spatial_sweep (cell:Program)(k levels:ℕ)(I:ℕ→ℕ→MachineState→Prop)(fee:ℕ→ℕ→ℕ)
    (pcI:∀h j s z,I h j s → I h j {s with pc:=z})
    (keep:∀h j s,I h j s → s.indices 190345=h ∧ s.indices 190521=j ∧ s.indices 190522=k ∧ s.indices 190524=levels)
    (step:∀h j s,h<levels → j<k → I h j s →
      ∃t f,execute cell t {s with pc:=0}=some f ∧ Halted cell f ∧ t≤fee h j ∧ I h (j+1) f)
    (next:∀h s,h<levels → I h k s → I (h+1) 0 (spatialNextState s))
    (s:MachineState)(init:I 0 0 s):
    ∃t f,execute (indexedSpatialSweep cell) t {s with pc:=0}=some f ∧ Halted (indexedSpatialSweep cell) f ∧
      t≤(∑h∈Finset.range levels,((∑j∈Finset.range k,(fee h j+2))+9))+1 ∧ I levels 0 f:=by
  let cost:=fun h:ℕ=>(∑j∈Finset.range k,(fee h j+2))+7
  have row (h:ℕ)(a:MachineState)(hl:h<levels)(ia:I h 0 a)(_h:a.indices 190345=h)(_levels:a.indices 190524=levels):
      ∃t f,execute (indexedSpatialRow cell) t {a with pc:=0}=some f ∧ Halted (indexedSpatialRow cell) f ∧ t≤cost h ∧
        I (h+1) 0 f ∧ f.indices 190345=h+1 ∧ f.indices 190524=levels:=by
    have inside(j:ℕ)(v:MachineState)(jl:j<k)(iv:I h j v)(_j:v.indices 190521=j)(_dim:v.indices 190522=k):
        ∃t f,execute cell t {v with pc:=0}=some f ∧ Halted cell f ∧ t≤fee h j ∧
          I h (j+1) f ∧ f.indices 190521=j+1 ∧ f.indices 190522=k:=by
      obtain ⟨t,f,ex,hh,time,nxt⟩:=step h j v hl jl iv
      exact ⟨t,f,ex,hh,time,nxt,(keep _ _ _ nxt).2.1,(keep _ _ _ nxt).2.2.1⟩
    obtain ⟨u,g,go,hg,time,ig,_,_⟩:=scan_by_local_price 190521 190522 k cell (I h) (fee h) inside a ia
      (keep _ _ _ ia).2.1 (keep _ _ _ ia).2.2.1
    obtain ⟨tick,ht,_⟩:=advance_spatial_level g
    let f:=relocateState (Scan.code 190521 190522 cell).length (spatialNextState g)
    have advance:I (h+1) 0 f:=pcI _ _ _ _ (next h g hl ig)
    exact ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hg tick,halted_sequence _ _ _ ht,
      by change u+1+5≤_;dsimp [cost];omega,advance,(keep _ _ _ advance).1,(keep _ _ _ advance).2.2.2⟩
  obtain ⟨t,f,ex,hh,time,done,_,_⟩:=scan_by_local_price 190345 190524 levels (indexedSpatialRow cell) (fun h=>I h 0) cost
    row s init (keep _ _ _ init).1 (keep _ _ _ init).2.2.2
  exact ⟨t,_,ex,hh,by simpa [cost] using time,pcI _ _ _ _ done⟩
end NLARootBatch.MomentConstruction
end
