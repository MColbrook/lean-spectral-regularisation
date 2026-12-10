module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLANaturalIndexCode NLABalancedRecoveryStageSequence
open scoped BigOperators

def countSpatialLevel:List Assignment:=[.literal 190521 0,.literal 190529 1,.add 190345 190345 190529]
def spatialRow (cell:Program):=sequenceProgram (Scan.code 190521 190522 cell) (program countSpatialLevel)
def spatialSweep (cell:Program):=Scan.code 190345 190524 (spatialRow cell)

theorem count_spatial_level (a:MachineState):
    let f:=run countSpatialLevel a
    f.indices 190521=0 ∧ f.indices 190345=a.indices 190345+1 ∧ f.indices 190522=a.indices 190522 ∧
    f.indices 190524=a.indices 190524 ∧ f.memory=a.memory ∧ f.registers=a.registers:=by
  simp [countSpatialLevel,run,applyAssignment,destination,value,run_memory,run_reals]

theorem run_spatial_sweep (cell:Program)(k levels:ℕ)(I:ℕ→ℕ→MachineState→Prop)(fee:ℕ→ℕ→ℕ)
    (pcI:∀h j s z,I h j s → I h j {s with pc:=z})
    (keep:∀h j s,I h j s → s.indices 190345=h ∧ s.indices 190521=j ∧ s.indices 190522=k ∧ s.indices 190524=levels)
    (step:∀h j s,h<levels → j<k → I h j s →
      ∃t f,execute cell t {s with pc:=0}=some f ∧ Halted cell f ∧ t≤fee h j ∧ I h (j+1) f)
    (next:∀h s,h<levels → I h k s → I (h+1) 0 (run countSpatialLevel {s with pc:=0}))
    (s:MachineState)(init:I 0 0 s):
    ∃t f,execute (spatialSweep cell) t {s with pc:=0}=some f ∧ Halted (spatialSweep cell) f ∧
      t≤(∑h∈Finset.range levels,((∑j∈Finset.range k,(fee h j+2))+7))+1 ∧ I levels 0 f:=by
  let cost:=fun h:ℕ=>(∑j∈Finset.range k,(fee h j+2))+5
  have row (h:ℕ)(a:MachineState)(hl:h<levels)(ia:I h 0 a)(_h:a.indices 190345=h)(_levels:a.indices 190524=levels):
      ∃t f,execute (spatialRow cell) t {a with pc:=0}=some f ∧ Halted (spatialRow cell) f ∧ t≤cost h ∧
        I (h+1) 0 f ∧ f.indices 190345=h+1 ∧ f.indices 190524=levels:=by
    have inside(j:ℕ)(v:MachineState)(jl:j<k)(iv:I h j v)(_j:v.indices 190521=j)(_dim:v.indices 190522=k):
        ∃t f,execute cell t {v with pc:=0}=some f ∧ Halted cell f ∧ t≤fee h j ∧
          I h (j+1) f ∧ f.indices 190521=j+1 ∧ f.indices 190522=k:=by
      obtain ⟨t,f,ex,hh,time,nxt⟩:=step h j v hl jl iv
      exact ⟨t,f,ex,hh,time,nxt,(keep _ _ _ nxt).2.1,(keep _ _ _ nxt).2.2.1⟩
    obtain ⟨u,g,go,hg,time,ig,_,_⟩:=scan_by_local_price 190521 190522 k cell (I h) (fee h) inside a ia
      (keep _ _ _ ia).2.1 (keep _ _ _ ia).2.2.1
    let g0:MachineState:={g with pc:=0}
    obtain ⟨tick,ht,_⟩:=program_correct countSpatialLevel g0 rfl
    let f:=relocateState (Scan.code 190521 190522 cell).length (run countSpatialLevel g0)
    have advance:I (h+1) 0 f:=pcI _ _ _ _ (next h g hl ig)
    exact ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hg tick,halted_sequence _ _ _ ht,
      by change u+1+3≤_;dsimp [cost];omega,advance,(keep _ _ _ advance).1,(keep _ _ _ advance).2.2.2⟩
  obtain ⟨t,f,ex,hh,time,done,_,_⟩:=scan_by_local_price 190345 190524 levels (spatialRow cell) (fun h=>I h 0) cost
    row s init (keep _ _ _ init).1 (keep _ _ _ init).2.2.2
  exact ⟨t,_,ex,hh,by simpa [cost] using time,pcI _ _ _ _ done⟩
end NLARootBatch.MomentConstruction
end
