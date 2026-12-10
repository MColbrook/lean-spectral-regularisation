module

public import SpectralRegularisation.Implementation.RootBatchReferenceMomentParametersWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedHighCutoffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups
  NLABalancedRecoveryStageSequence NLAIndividualReferenceSelector

def measuredMomentSetup:=sequenceProgram prepareMomentParameters highPrecisionScan

theorem setup_observed_moments {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {b ready selected:MachineState}
    (obs:RoundObservation p A base k b ready selected) (flag:selected.indices 114016=2)
    (a:MachineState) (pc:a.pc=0) (dim:a.indices 180000=p.n):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let τ:=spatialCutoff p.n
    let G:=groupCount level
    a.indices 180012=G → (∀ g,StoredRun level (a.indices 180013) g a.memory) →
    ∃ t f,execute measuredMomentSetup t a=some f ∧ Halted measuredMomentSetup f ∧
      t≤13*G+8*Nat.clog 2 (2*p.n)+11*Nat.clog 2 (highCount level τ+1)+62 ∧
      f.indices 185150=highCount level τ ∧ f.indices 185151=τ ∧
      f.indices 186203=momentPrecision τ p.n ∧ f.indices 190379=taylorDepth τ p.n ∧ f.indices 190302=τ+14 ∧
      f.memory=a.memory ∧ (∀ i:Fin p.n,i.val<f.indices 185150 ↔ τ<2^(level i)) ∧
      f.indices 185150*τ≤322*p.n*p.L ∧ f.indices 185150≤p.n ∧
      (∀ g,StoredRun level (f.indices 180013) g f.memory) ∧ f.indices 180000=p.n ∧ f.indices 180012=G ∧
      (∀ j,5≤j → j∉highIndexChanges → j∉[181223,185150,185151,186203,190302] →
        (j<190377 ∨ 190389<j) → f.indices j=a.indices j) ∧
      ∀ j,4≤j → (j<185150 ∨ 185153<j) → f.registers j=a.registers j:=by
  intro levels level τ G count rows
  obtain ⟨u,s,pre,hp,up,tau,prec,tay,T,lg,mem,regs,ix⟩:=prepare_moment_parameters a pc p.n dim
  let c:={s with pc:=0}
  have dirs:c.indices 180013=a.indices 180013:=ix _ (by decide) (by decide)
  have ccount:c.indices 180012=G:=(ix _ (by decide) (by decide)).trans count
  have m:c.memory=a.memory:=mem
  have words:∀ g,StoredRun level (c.indices 180013) g c.memory:=by rw [dirs,m];exact rows
  obtain ⟨v,f,ex,halt,clock,D,Q,mm,ordering,mass,hn,fi,fr⟩:=observed_high_cutoff obs flag τ c rfl tau ccount words
  let out:=relocateState prepareMomentParameters.length f
  have kept(j:ℕ)(big:5≤j)(safe:j∉highIndexChanges)(exempt:j∉[181223,185150,185151,186203,190302])
      (far:j<190377 ∨ 190389<j):out.indices j=a.indices j:=by
    simp at exempt
    exact (fi j big safe (by tauto) (by tauto)).trans (ix j (by simp;tauto) far)
  have keptDir:out.indices 180013=a.indices 180013:=kept _ (by decide) (by decide) (by decide) (by decide)
  have allMem:out.memory=a.memory:=mm.trans mem
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ pre hp ex,halted_sequence _ _ _ halt,?_,D,Q,
    (fi _ (by decide) (by decide) (by decide) (by decide)).trans prec,
    (fi _ (by decide) (by decide) (by decide) (by decide)).trans tay,
    (fi _ (by decide) (by decide) (by decide) (by decide)).trans T,allMem,ordering,mass,hn,?_,
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans dim,
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans count,kept,?_⟩
  · change u+1+v≤13*G+8*Nat.clog 2 (2*p.n)+11*Nat.clog 2 (highCount level τ+1)+62
    have cap:v≤13*G+21+11*Nat.clog 2 (highCount level τ+1):=by
      dsimp only [G,level,levels];omega
    omega
  · rw [keptDir,allMem];exact rows
  · intro j hj outside;exact (fr j hj outside).trans (congrFun regs j)
end NLARootBatch.MomentGeometry
end
