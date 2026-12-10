module

public import SpectralRegularisation.Implementation.RootAssemblyQRGuardedMatchedStepWork
public import SpectralRegularisation.Implementation.RootAssemblyQRColumnLoopCompilerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

def qrTraversal (load:Program):Program:=columnLoop (sequenceProgram load guardedMatchedQRStep)

def qrTraversalTariff {n:ℕ} (level:Fin n→ℕ) (loadCost:Fin n→ℕ) (i:Fin n):ℕ:=
  loadCost i+52000*(n+1)*(2^(level i)+1)+70*n+30*i.val+552*2^(level i)+457+traversalMaintenance level i

def qrTraversalTotal {n:ℕ} (level:Fin n→ℕ) (cost:Fin n→ℕ) (k:ℕ):ℕ:=
  ∑ l ∈ Finset.range k,if h:l<n then qrTraversalTariff level cost ⟨l,h⟩ else 0

def ReferencePort (i:ℕ):Prop:=i∈[114003,114352,120002,120003,120004]

def ViewStable (view:MachineState→Prop) (packed:ℕ):Prop:=
  ∀ a f:MachineState,view a → a.indices 31 ≤ f.indices 31 →
    (∀ z:ℕ,z<packed → f.memory z=a.memory z) → (∀ i:ℕ,ReferencePort i → f.indices i=a.indices i) → view f

structure QRHead {n k:ℕ} (level:Fin n→ℕ) (view:MachineState→Prop) (packed:ℕ) (s:MachineState)
    (Q:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ):Prop where
  source:view s
  dim:s.indices 178100=n
  rank:s.indices 178101=k
  prior:PreviousBank level Q s
  place:QRPlanePlacement s n packed
  above:packed+8*n ≤ s.indices 178110
  dense:DenseFactors Q R s

def ActualQRLoader {n:ℕ} (code:Program) (x:Fin n→EuclideanSpace ℂ (Fin n)) (level:Fin n→ℕ)
    (view:MachineState→Prop) (packed:ℕ) (loadCost:Fin n→ℕ):Prop:=
  ∀ (i:Fin n) (Q:Matrix (Fin n) (Fin i.val) ℂ) (R:Matrix (Fin i.val) (Fin i.val) ℂ)
    (s:MachineState),s.pc=0 → QRHead level view packed s Q R →
    ∃ (t:ℕ) (f:MachineState),execute code t s=some f ∧ Halted code f ∧ t ≤ loadCost i ∧
      QRHead level view packed f Q R ∧ f.indices 178103=2^(level i) ∧
      qrWords f (f.indices 178120) n=x i ∧ f.indices 178120+2*n ≤ f.indices 31 ∧ packed+8*n ≤ f.indices 178120

theorem qr_head_pc {n k packed:ℕ} {level:Fin n→ℕ} {view:MachineState→Prop} {s:MachineState}
    {Q:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ} (v:ViewStable view packed)
    (head:QRHead level view packed s Q R) (pc:ℕ):QRHead level view packed {s with pc:=pc} Q R:=by
  have ff:QRTableFrame s {s with pc:=pc}:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  exact ⟨v _ _ head.source le_rfl (fun _ _=>rfl) (fun _ _=>rfl),head.dim,head.rank,fun j prev=>(head.prior j prev).transport ff,
    head.place.transport ff,head.above,dense_factors_transport head.dense ff⟩

theorem run_physical_qr_traversal {n packed:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n))
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (level:Fin n→ℕ) (desc:Antitone level)
    (biorth:∀ i j,w i (x j)=if i=j then 1 else 0) (dual:∀ i,‖w i‖ ≤ ((2^(2^(level i)):ℕ):ℝ))
    (normalized:∀ i,‖x i‖ ≤ 2) (budget:∀ i,(2*n)^4 ≤ 2^(2^(level i)))
    (load:Program) (cost:Fin n→ℕ) (view:MachineState→Prop) (stable:ViewStable view packed)
    (loader:ActualQRLoader load x level view packed cost) (s:MachineState) (pc:s.pc=0)
    (start:QRHead level view packed s (0:Matrix (Fin n) (Fin 0) ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ)):
    ∃ (ticks:ℕ) (f:MachineState) (Q R:Matrix (Fin n) (Fin n) ℂ),
      execute (qrTraversal load) ticks s=some f ∧ Halted (qrTraversal load) f ∧
      ticks ≤ (∑ i,qrTraversalTariff level cost i)+1 ∧ QRPrefix le_rfl x (fun i=>2^(level i)) Q R ∧
      UnitColumns Q ∧ QRHead level view packed f Q R:=by
  let Inv:ℕ→MachineState→Prop:=fun k a=>∃ (h:k ≤ n) (Q:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ),
    QRPrefix h x (fun i=>2^(level i)) Q R ∧ UnitColumns Q ∧ QRHead level view packed a Q R
  have ports k a (h:Inv k a):a.indices 178101=k ∧ a.indices 178100=n:=by
    obtain ⟨_,_,_,_,_,head⟩:=h;exact ⟨head.rank,head.dim⟩
  have step k a (next:k<n) (h:Inv k a) (p:a.pc=0):
      ∃ t f,execute (sequenceProgram load guardedMatchedQRStep) t a=some f ∧ Halted (sequenceProgram load guardedMatchedQRStep) f ∧
        Inv (k+1) {f with pc:=0} ∧ qrTraversalTotal level cost k+t+2 ≤ qrTraversalTotal level cost (k+1):=by
    let i:Fin n:=⟨k,next⟩
    obtain ⟨_,Q,R,cert,unit,head⟩:=h
    obtain ⟨t,g,read,done,pay,loaded,bt,data,span,apart⟩:=loader i Q R a p head
    let z:MachineState:={g with pc:=0}
    have startG:=qr_head_pc stable loaded 0
    obtain ⟨u,f,B,T,go,halt,bill,newCert,newDense,newUnit,prev,loc,dim,rank,qp,_,front,mem,idx⟩:=
      guarded_matched_qr_step next x level w Q R z rfl i rfl bt data span apart cert biorth desc dual (normalized i) (budget i)
        startG.prior startG.place startG.above startG.dense unit startG.dim startG.rank
    have back:view f:=stable z f startG.source front mem idx
    have doneF:QRHead level view packed f B T:=⟨back,dim,rank,prev,loc,startG.above.trans_eq qp.symm,newDense⟩
    have reset:=qr_head_pc stable doneF 0
    refine ⟨_,_,execute_sequence _ _ a g f t u read done go,halted_sequence _ _ _ halt,⟨next,B,T,newCert,newUnit,reset⟩,?_⟩
    unfold qrTraversalTotal
    rw [Finset.sum_range_succ,dif_pos next]
    unfold qrTraversalTariff
    change u ≤ 52000*(n+1)*(2^(level ⟨k,next⟩)+1)+70*n+30*k+552*2^(level ⟨k,next⟩)+454+traversalMaintenance level ⟨k,next⟩ at bill
    change t ≤ cost ⟨k,next⟩ at pay
    simp only [Fin.val_mk]
    omega
  have init:Inv 0 s:=⟨Nat.zero_le _,0,0,empty_qr_prefix _ _ _ _,fun _ j=>Fin.elim0 j,start⟩
  obtain ⟨t,f,run,halt,all,charge⟩:=run_column_loop _ n Inv (qrTraversalTotal level cost) ports step n 0 s (by omega) pc init
  obtain ⟨_,Q,R,cert,unit,head⟩:=all
  have endCost:qrTraversalTotal level cost n=∑ i,qrTraversalTariff level cost i:=by
    unfold qrTraversalTotal
    rw [Finset.sum_range];simp
  have zero:qrTraversalTotal level cost 0=0:=by simp [qrTraversalTotal]
  rw [zero,Nat.zero_add,endCost] at charge
  exact ⟨t,_,Q,R,run,halt,charge,cert,unit,qr_head_pc stable head _⟩
end NLARootMixedQR
end
