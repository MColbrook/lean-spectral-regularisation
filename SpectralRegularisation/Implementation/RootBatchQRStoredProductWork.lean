module

public import SpectralRegularisation.Implementation.RootBatchQRCallPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient NLARealRegisterFrames
def qrCommitArgs : List Assignment:=[.literal 178099 0,.add 178121 31 178099,.literal 178098 2,.mul 178098 178098 132701,.add 31 31 178098]
def qrOneProduct (adj : Bool):=sequenceProgram (qrSetup adj) (sequenceProgram packedBlockProgram (program qrCommitArgs))
def qrInputProduct (a : MachineState) (rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : EuclideanSpace ℂ (Fin rows):=
  WithLp.toLp 2 (fun i=>∑ k∈Finset.range w,groupEntry mat i.val k*complexWord a.memory (a.indices 178120+2*k))
theorem QRCallPorts.product {a c : MachineState} {adj : Bool} (cfg : QRCallPorts a c adj)
    (rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : qrExactProduct c rows w mat=qrInputProduct a rows w mat:=by
  ext i
  change trueComplexProduct c w mat i.val=_
  unfold trueComplexProduct
  change _=∑ k∈Finset.range w,groupEntry mat i.val k*complexWord a.memory (a.indices 178120+2*k)
  apply Finset.sum_congr rfl;intro k _
  congr 1
  apply Complex.ext
  · change rawComponent c false k=_;unfold rawComponent;rw [cfg.vec,cfg.stride,cfg.memory];simp [complexWord,Nat.mul_comm]
  · change rawComponent c true k=_;unfold rawComponent;rw [cfg.vec,cfg.stride,cfg.memory];change a.memory (a.indices 178120+1+k*2)=a.memory (a.indices 178120+2*k+1);congr 1;omega
theorem qr_kernel_height {a f : MachineState} {t : ℕ} (ex : execute packedBlockProgram t a=some f) :
    f.indices 132701=a.indices 132701:=by
  apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
theorem qr_stored_product {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (adj : Bool) (mat : Bool→ℕ→ℕ→ℝ)
    (src : QRTableSource a adj N j b mat) (span : a.indices 178120+2*(if adj then N else j)≤a.indices 31)
    (amp : ∀ k,k<(if adj then N else j) → ‖complexWord a.memory (a.indices 178120+2*k)‖≤16*(N:ℝ)*groupScale (8*b)) :
    let w:=if adj then N else j
    let rows:=if adj then j else N
    ∃ t f,execute (qrOneProduct adj) t a=some f ∧ Halted (qrOneProduct adj) f ∧
      t≤4*(w*(7*(26*(8*b))+37)+rows*(7*(26*(8*b))+27)+34)+30*rows+28 ∧
      f.indices 178121=a.indices 31+4*(w+rows) ∧ f.indices 31=f.indices 178121+2*rows ∧
      ‖qrWords f (f.indices 178121) rows-qrInputProduct a rows w mat‖≤(groupScale b)⁻¹^20 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x):=by
  intro w rows
  obtain ⟨g,setup,hs,reset⟩:=qr_setup adj a pc
  let c:={g with pc:=0}
  have cfg : QRCallPorts a c adj:=by change QRCallPorts a {g with pc:=0} adj;rw [reset];exact qr_call_ports a adj
  have scene:=src.scene cfg span amp
  have height : rows≤N:=by cases adj <;> simp [rows,src.small]
  obtain ⟨t,f,ex,hf,bound,top,_,err,old⟩:=qr_packed_product c rfl scene cfg.counter cfg.unit cfg.gain height src.budget
  change t≤4*(w*(7*(26*(8*b))+37)+rows*(7*(26*(8*b))+27)+34)+30*rows+2 at bound
  let d:={f with pc:=0}
  obtain ⟨com,hc,_⟩:=program_correct qrCommitArgs d rfl
  have din : d.indices 132701=rows:=(qr_kernel_height ex).trans scene.parameters.height
  have ptr : (run qrCommitArgs d).indices 178121=f.indices 31 ∧ (run qrCommitArgs d).indices 31=f.indices 31+2*rows:=by
    simp [qrCommitArgs,run,applyAssignment,destination,value,din];rfl
  have mem : (run qrCommitArgs d).memory=f.memory:=run_memory _ _
  have comb:=execute_sequence _ _ _ _ _ _ _ ex hf com
  have ch:=halted_sequence packedBlockProgram (program qrCommitArgs) _ hc
  rw [cfg.frontier] at top old
  rw [cfg.product] at err
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup hs comb,halted_sequence _ _ _ ch,?_,ptr.1.trans top,?_,?_,?_⟩
  · change 19+1+(t+1+5)≤_;omega
  · change (run qrCommitArgs d).indices 31=(run qrCommitArgs d).indices 178121+2*rows;rw [ptr.1,ptr.2]
  · have savedVec : qrWords (run qrCommitArgs d) ((run qrCommitArgs d).indices 178121) rows=qrWords f (f.indices 31) rows:=by
      ext i;change complexWord (run qrCommitArgs d).memory ((run qrCommitArgs d).indices 178121+2*i.val)=complexWord f.memory (f.indices 31+2*i.val)
      rw [mem,ptr.1]
    change ‖qrWords (run qrCommitArgs d) ((run qrCommitArgs d).indices 178121) rows-qrInputProduct a rows w mat‖≤_
    rw [savedVec];exact err
  · intro x hx;exact (congrFun mem x).trans ((old x hx).trans (congrFun cfg.memory x))
end NLARootBatch.Packed
end
