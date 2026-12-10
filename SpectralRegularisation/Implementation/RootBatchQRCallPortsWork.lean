module

public import SpectralRegularisation.Implementation.RootBatchQRCallSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
structure QRCallPorts (a c : MachineState) (adj : Bool) : Prop where
  width : c.indices 132700=a.indices (if adj then 178100 else 178101)
  height : c.indices 132701=a.indices (if adj then 178101 else 178100)
  bits : c.indices 132702=a.indices 178102
  col : ∀ p : Bool,c.indices (columnPort p)=a.indices (qrMatrixPort adj (if p then 1 else 0))
  bias : ∀ p : Bool,c.indices (biasPort p)=a.indices (qrMatrixPort adj (if p then 3 else 2))
  vec : ∀ p : Bool,c.indices (vectorPort p)=a.indices 178120+(if p then 1 else 0)
  stride : c.indices 132704=2
  counter : c.indices 132752=0
  unit : c.indices 132758=1
  frontier : c.indices 31=a.indices 31
  memory : c.memory=a.memory
  mesh : c.registers 132730=a.registers 178100
  shift : c.registers 132731=a.registers 178101
  radix : c.registers 132732=a.registers 178102
  power : c.registers 132733=a.registers (qrMatrixPort adj 4)
  gain : c.registers 132799=1
theorem qr_call_ports (a : MachineState) (adj : Bool) : QRCallPorts a (qrSetupImage a adj) adj:=by
  cases adj <;> constructor
  all_goals first
    | solve | simp [qrSetupImage,qrSetupArgs,run,applyAssignment,destination,value,qrMatrixPort]
    | intro side;cases side <;> simp [qrSetupImage,qrSetupArgs,run,applyAssignment,destination,value,qrMatrixPort,columnPort,biasPort,vectorPort]
theorem QRTableSource.scene {a c : MachineState} {adj : Bool} {N j b : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (src : QRTableSource a adj N j b mat) (cfg : QRCallPorts a c adj)
    (span : a.indices 178120+2*(if adj then N else j)≤a.indices 31)
    (amp : ∀ k,k<(if adj then N else j) → ‖complexWord a.memory (a.indices 178120+2*k)‖≤16*(N:ℝ)*groupScale (8*b)) :
    ComplexGroup c N (8*b) (if adj then j else N) (if adj then N else j) mat:=by
  have bits : (2*N)^4≤2^(8*b):=src.budget.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have wd : c.indices 132700=(if adj then N else j):=cfg.width.trans (by cases adj <;> first | exact src.dim | exact src.rank)
  have ht : c.indices 132701=(if adj then j else N):=cfg.height.trans (by cases adj <;> first | exact src.dim | exact src.rank)
  have params : GroupPrecision c N (8*b) (if adj then j else N) (if adj then N else j):=
    ⟨wd,ht,cfg.bits.trans src.bits,cfg.mesh.trans src.mesh,cfg.shift.trans src.shift,cfg.radix.trans src.radix,
    cfg.power.trans src.power,src.positive,(by cases adj <;> simp [src.small]),bits⟩
  refine ⟨params,src.entries,?_,?_,?_,?_,?_⟩
  · intro vi k hk;unfold rawComponent;rw [cfg.vec,cfg.stride,cfg.memory]
    have lim:=amp k hk
    cases vi
    · simpa [complexWord,Nat.mul_comm] using (Complex.abs_re_le_norm (complexWord a.memory (a.indices 178120+2*k))).trans lim
    · change |a.memory (a.indices 178120+1+k*2)|≤_
      rw [show a.indices 178120+1+k*2=a.indices 178120+2*k+1 by omega]
      exact (Complex.abs_im_le_norm (complexWord a.memory (a.indices 178120+2*k))).trans lim
  · intro vi k hk;rw [cfg.vec,cfg.stride,cfg.frontier];cases vi <;> simp <;> omega
  · intro p;rw [cfg.col,cfg.frontier];exact src.cols p
  · intro p;rw [cfg.bias,cfg.frontier];exact src.biases p
  · intro p;rw [cfg.col,cfg.bias,cfg.memory];exact src.stored p
end NLARootBatch.Packed
end
