module

public import SpectralRegularisation.Implementation.RootAssemblyQRGuardedMatchedStepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRGuardArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRMatchedStepArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatchedPhysicalStepWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatchedProtectedPortsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRGroupTraversalPriceWork
public import SpectralRegularisation.Implementation.RootBatchQRColumnAfterGuardWork
public import SpectralRegularisation.Implementation.RootBatchQRPrepareSourceFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct

theorem guarded_matched_qr_step_with_arena {n k packed:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (level:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a:MachineState) (pc:a.pc=0) (i:Fin n) (ix:i.val=k)
    (bits:a.indices 178103=2^(level i)) (input:qrWords a (a.indices 178120) n=x i)
    (span:a.indices 178120+2*n ≤ a.indices 31) (outside:packed+8*n ≤ a.indices 178120)
    (old:QRPrefix next.le x (fun j=>2^(level j)) A R) (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (desc:Antitone level)
    (dual:∀ i,‖w i‖ ≤ ((2^(2^(level i)):ℕ):ℝ)) (normalized:‖x i‖ ≤ 2) (budget:(2*n)^4 ≤ 2^(2^(level i)))
    (prior:PreviousBank level A a) (place:QRPlanePlacement a n packed) (before:packed+8*n ≤ a.indices 178110)
    (dense:DenseFactors A R a) (units:UnitColumns A) (dim:a.indices 178100=n) (rank:a.indices 178101=k):
    ∃ (t:ℕ) (f:MachineState) (B:Matrix (Fin n) (Fin (k+1)) ℂ) (T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      execute guardedMatchedQRStep t a=some f ∧ Halted guardedMatchedQRStep f ∧
      t ≤ 52000*(n+1)*(2^(level i)+1)+70*n+30*k+552*2^(level i)+454+traversalMaintenance level i ∧ f.indices 31≤a.indices 31+2*n*k+28*n+22*k+4 ∧
      QRPrefix next x (fun j=>2^(level j)) B T ∧ DenseFactors B T f ∧ UnitColumns B ∧
      PreviousBank level B f ∧ QRPlanePlacement f n packed ∧ f.indices 178100=n ∧ f.indices 178101=k+1 ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧ a.indices 31 ≤ f.indices 31 ∧
      (∀ z:ℕ,z<packed → f.memory z=a.memory z) ∧
      (∀ port:ℕ,port∈[114003,114352,120002,120003,120004] → f.indices port=a.indices port):=by
  rcases i with ⟨i,iv⟩
  change i=k at ix
  subst i
  let i:Fin n:=⟨k,next⟩
  have pos:1 ≤ n:=by omega
  obtain ⟨u,g,prep,stop,areaG,ready,yes,no⟩:=prepare_physical_qr_bank_with_arena a pc dim rank bits pos budget dense units place before (prior_when_positive next.le prior)
  have cost:=actual_prepare_price i level desc rank bits prior u yes no
  have start:=qr_column_start_of_guard ready before span input (Or.inr outside)
  let z:MachineState:={g with pc:=0}
  have frame:QRTableFrame g z:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨v,f,B,T,run,halt,price,areaF,cert,stored,unit,bank,loc,_,_,fDim,fRank,fBits,fQ,fR,top,mem⟩:=
    matched_physical_qr_step_with_arena next x (fun j=>2^(level j)) w A R z rfl start.precision start.vector start.live old biorth
      (fun _ _ lt=>Nat.pow_le_pow_right (by decide) (desc lt.le)) dual normalized (start.table.transport frame) (start.place.transport frame)
      start.above (dense_factors_transport start.dense frame) units start.dim start.rank
  obtain ⟨pSort,pSq,pX,pW,pL,pMem⟩:=qr_prepare_source_frame prep ready place
  obtain ⟨sX,sW,sL,sSq,sSort,_,_,_⟩:=matched_step_protected_ports run
  let out:=relocateState qrPrepareBank.length f
  have tail:QRTableFrame f out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  refine ⟨_,out,B,T,execute_sequence _ _ a g f u v prep stop run,halted_sequence _ _ _ halt,?_,show f.indices 31≤_ by change f.indices 31=g.indices 31+28*n+22*k+4 at areaF;omega,cert,
    dense_factors_transport stored tail,unit,?_,loc.transport tail,fDim,fRank,fQ.trans ready.qbase,fR.trans ready.rbase,
    ready.frontier.trans top,?_,?_⟩
  · change u+1+v ≤ _
    change u+qrReplayCost n (2^(level ⟨k,next⟩)) ≤ traversalMaintenance level ⟨k,next⟩ at cost
    omega
  · intro j jq
    have h:j=i:=Fin.ext (by change j.val=k;omega)
    subst j
    exact bank.transport tail
  · intro addr below
    exact (mem addr (by have h:=start.above;change packed+8*n ≤ z.indices 178110 at h;omega) (Or.inl below)).trans (pMem addr below)
  · intro port hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact sSq.trans pSq
    · exact sSort.trans pSort
    · exact sX.trans pX
    · exact sW.trans pW
    · exact sL.trans pL
end NLARootMixedQR
end
