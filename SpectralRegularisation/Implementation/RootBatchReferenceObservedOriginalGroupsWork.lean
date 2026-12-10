module

public import SpectralRegularisation.Implementation.RootBatchReferenceInstallOriginalGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedThinTotalPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLAResolventTrueVectors
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector

theorem observed_original_thin_groups {p : Parameters} {r l F G j : ℕ} {A base : CMatrix p.n} {checkpoint ready selected : MachineState}
    (obs : RoundObservation p A base j checkpoint ready selected) (flag : selected.indices 114016=2)
    (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n checkpoint)
    (left : Bool) (s : MachineState) (pc : s.pc=0) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let w:=numeratorWidth left r l
    let N:=groupCount lev
    let table:=s.indices 180013
    let active:=s.indices (descriptorBasePort left)
    let floor:=s.indices 183049
    s.indices 178100=p.n → s.indices 180012=N →
    F≤active → G≤active → table+5*N≤active → active+21*N≤floor → floor≤s.indices 31 →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s →
    (∀ g,StoredRun lev table g s.memory) →
    ∃ (times : List ℕ) (last : MachineState),
      let body:=constructThinGroup left
      let out:=countedExit body last
      times.length=N ∧ ExecutedGroups body (groupStart s) times last ∧
      execute (countedGroups body) (times.sum+2*N+4) s=some out ∧ Halted (countedGroups body) out ∧
      out.indices 181220=N ∧ out.indices 180012=N ∧
      ThinSweepState left D levels F G table active floor N s.memory out ∧
      s.indices 31≤out.indices 31 ∧
      (∀ x,x<s.indices 31 → (∀ g : Fin N,∀ i,isThinOffset i → x≠active+21*g.val+i) → out.memory x=s.memory x) ∧
      (∀ g : Fin N,OriginalReadableThin left D levels (active+21*g.val) (runStart lev g) (groupSize lev g)
        (2^groupLevel lev g) floor (out.indices 31) out.memory) ∧
      times.sum+2*N+4 ≤ 23*p.n*w+136*p.n+94*p.n^2+4508*p.n*p.L+
        10000*(p.n*(w+1)^2+322*p.n*p.L*(w+1)+p.n^2)+2*p.n+4 := by
  intro levels lev w N table active floor dim count FV GV dir area room view raw groups
  obtain ⟨time,last,len,path,run,halt,serial,total,kept,front,frame,stored,price⟩:=
    install_original_thin_groups D ready left s pc dim count FV GV dir area room view raw groups
  have cap:=price.trans (observed_thin_total_price obs flag D matchW left)
  have howmany : N≤p.n:=count_le_dimension lev
  exact ⟨time,last,len,path,run,halt,serial,total,kept,front,frame,stored,Nat.add_le_add_right (Nat.add_le_add cap (Nat.mul_le_mul_left 2 howmany)) 4⟩
end NLARootBatch.ReferenceTransport
end
