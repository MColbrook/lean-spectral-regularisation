module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrecomputeFrameWork
public import SpectralRegularisation.Implementation.RootBatchSignedGroupQueryWork

@[expose] public section

/-! Composition of the table builder and the signed query. Prepared
column and bias words are produced from the input rectangle before the
query; its sign multiplier is computed from the actual selector words. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather
  NLARootLocalStagePotential NLAResolventTrueVectors

def prepareAndQuery := sequenceProgram prepare signedQuery

theorem prepared_signed_group {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (ticks : ℕ) (signs : Signed p D z a f ticks)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits rows : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<n,-H≤M i j ∧ M i j≤H) (first : s.indices 131045=0)
    (rh : s.indices 131040=rows) (nw : s.indices 131041=n) (hH : s.registers 131042=(H:ℝ))
    (rd : s.registers 131041=((2^bits:ℕ):ℝ)) (rectangle : ∀ i<rows,∀ j<n,word s i j=(M i j:ℝ))
    (apart : s.indices 131042+rows*n≤s.indices 131043) (out : s.indices 131043+rows≤s.indices 131044)
    (dim : s.indices 131000=n) (hi : s.indices 131011=rows) (kb : s.indices 131012=bits)
    (zb : s.indices 131022=0) (hBind : s.registers 131010=(H:ℝ))
    (radix : s.registers 131015=((2^bits:ℕ):ℝ)) (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (cp : s.indices 131001=s.indices 131044) (bp : s.indices 131013=s.indices 131043)
    (endPtr : s.indices 131014=s.indices 131044+n)
    (sr : s.indices 131002+n≤s.indices 131043) (sn : s.indices 131023<s.indices 131043)
    (raw : ∀ j<n,s.memory (s.indices 131002+j)=f.memory (rawSignBase side n a+j))
    (nom : s.memory (s.indices 131023)=f.memory (nominalSignBase side n a)) :
    ∃ t g,execute prepareAndQuery t s=some g ∧ Halted prepareAndQuery g ∧
      t≤4*rows+n*(15*rows+12)+11*n+rows*(7*bits+27)+22 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range n,(s.registers 131024*(M i j:ℝ))*
        f.memory (nominalSignBase side n a+j)) ∧
      (∀ x,x<s.indices 131043 → g.memory x=s.memory x) := by
  obtain ⟨t,mid,ex,halt,c,columns,bias,frame⟩:=prepared s pc bits rows n H M first rh nw hH rd rectangle apart out
  let b:={mid with pc:=0}
  have ix (i : ℕ) (lo : 0 < i) (small : i<131040) : b.indices i=s.indices i:=(protected_words ex i lo (Or.inl small)).1
  have reg (i : ℕ) (lo : 0 < i) (small : i<131040) : b.registers i=s.registers i:=(protected_words ex i lo (Or.inl small)).2
  have before (x : ℕ) (small : x<s.indices 131043) : b.memory x=s.memory x:=frame x (Or.inl small) (Or.inl (by omega))
  obtain ⟨u,last,run,done,clk,value,mem⟩:=signed_group_query p D z a f ticks signs b rfl side bits rows H M H1 radixSize bounds
    ((ix _ (by decide) (by decide)).trans dim) ((reg _ (by decide) (by decide)).trans hBind)
    ((ix _ (by decide) (by decide)).trans hi) ((ix _ (by decide) (by decide)).trans kb)
    ((ix _ (by decide) (by decide)).trans zb) ((reg _ (by decide) (by decide)).trans radix) ((reg _ (by decide) (by decide)).trans width)
    (by rw [ix 131013 (by decide) (by decide),ix 131014 (by decide) (by decide),bp,endPtr];omega)
    (fun j hj=>by unfold column;rw [ix 131001 (by decide) (by decide),cp];exact columns j hj)
    (fun i fi=>by rw [ix 131013 (by decide) (by decide),bp];exact bias i fi)
    (fun j hj=>by rw [ix 131002 (by decide) (by decide),before _ (by omega)];exact raw j hj)
    (by rw [ix 131023 (by decide) (by decide),before _ sn];exact nom)
  have joined:=execute_sequence prepare signedQuery s mid last t u ex halt run
  have stop:=halted_sequence prepare signedQuery last done
  refine ⟨_,_,joined,stop,by omega,?_,?_⟩
  · intro i fi
    simpa only [relocateState,ix 131014 (by decide) (by decide),reg 131024 (by decide) (by decide)] using value i fi
  · intro x xb
    exact (mem x (Or.inl (by rw [ix 131014 (by decide) (by decide),endPtr];omega))).trans (before x xb)

end NLARootBatch.Packed.Prepare
end
