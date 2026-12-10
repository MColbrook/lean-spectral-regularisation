module

public import SpectralRegularisation.Implementation.RootBatchSignedGroupQueryWork
public import SpectralRegularisation.Implementation.RootBatchResidentSignedTablesWork
public import SpectralRegularisation.Implementation.RootBatchGeneralCompactSignsWork

@[expose] public section

/-! The table query depends on the physical sign alphabet and its
dyadic normalization. This interface is obtained from the executed
selector for compact panels of any rank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather
  NLARootLocalStagePotential NLAResolventTrueVectors

def rawBase (m n b : ℕ) (side : Bool) :=b+(if side then outerSignBase m n else twoPassLeftBase m n)
def nomBase (m n b : ℕ) (side : Bool) :=b+(if side then scaledOutputBase m n+n else scaledOutputBase m n)

structure SignBank (n : ℕ) (f : MachineState) (rawPtr nomPtr : Bool→ℕ) : Prop where
  dim : 0<n
  digits : ∃ k,scalingWitness true n k ∧ ∀ side : Bool,∃ σ : ℕ→ℤ,∀ j<n,
    (σ j=1 ∨ σ j= -1) ∧ -1≤σ j ∧ σ j≤1 ∧ f.memory (rawPtr side+j)=(σ j:ℝ) ∧
      f.memory (nomPtr side+j)=(σ j:ℝ)/(scalingDenominator true n k:ℝ)

theorem measured_bank {n m b k : ℕ} (hn : 0<n) (l r : Fin n→Fin m→ℂ) (logic f : MachineState)
    (rel : NLAMemoryBaseCompiler.CoreRel 110900 110901 b logic f)
    (s : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) l r logic.memory k) :
    SignBank n f (rawBase m n b) (nomBase m n b) := by
  refine ⟨hn,k,s.witness,?_⟩
  intro side
  let σ:=fun j=>integerSign (f.memory (rawBase m n b side+j))
  refine ⟨σ,?_⟩
  intro j hj
  have raw : f.memory (rawBase m n b side+j)=1 ∨ f.memory (rawBase m n b side+j)= -1 := by
    cases side
    · simpa only [rawBase,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,rel.memory] using s.leftSigns j hj
    · simpa only [rawBase,↓reduceIte,Nat.add_assoc,rel.memory] using s.rightSigns j hj
  obtain ⟨value,small,big⟩:=integer_sign _ raw
  refine ⟨?_,small,big,value,?_⟩
  · dsimp [σ,integerSign];split <;> simp
  change _=(integerSign _:ℝ)/_
  rw [←value]
  cases side
  · simpa only [rawBase,nomBase,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,rel.memory] using s.scaled.left j hj
  · simpa only [rawBase,nomBase,↓reduceIte,Nat.add_assoc,rel.memory] using s.scaled.right j hj


theorem bank_group_query {N : ℕ} (f : MachineState) (rawPtr nomPtr : Bool→ℕ) (h : SignBank N f rawPtr nomPtr)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits rows : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*N:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<N,-H≤M i j ∧ M i j≤H) (dim : s.indices 131000=N)
    (bound : s.registers 131010=(H:ℝ)) (height : s.indices 131011=rows) (precision : s.indices 131012=bits)
    (zero : s.indices 131022=0) (radix : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (apart : s.indices 131013+rows≤s.indices 131014)
    (columns : ∀ j<N,column s j=(preparePackedMatrix bits rows N H M).columns j)
    (biasWords : ∀ i<rows,s.memory (s.indices 131013+i)=(preparePackedMatrix bits rows N H M).rowBias i)
    (raw : ∀ j<N,s.memory (s.indices 131002+j)=f.memory (rawPtr side+j))
    (nom : s.memory (s.indices 131023)=f.memory (nomPtr side)) :
    ∃ t g,execute signedQuery t s=some g ∧ Halted signedQuery g ∧ t≤11*N+rows*(7*bits+27)+13 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range N,(s.registers 131024*(M i j:ℝ))*
        f.memory (nomPtr side+j)) ∧
      (∀ x,(x<s.indices 131014 ∨ s.indices 131014+rows≤x) → g.memory x=s.memory x) := by
  obtain ⟨k,witness,inputs⟩:=h.digits
  obtain ⟨σ,marks⟩:=inputs side
  let den:=(scalingDenominator true N k:ℝ)
  let b:={scaleState s with pc:=0}
  have st : execute queryScale 5 s=some (scaleState s) := by simp [execute,step,queryScale,pc,scaleState]
  have halt : Halted queryScale (scaleState s) := rfl
  have signWord (j : ℕ) (hj : j<N) : sign b j=(σ j:ℝ):=by
    simp only [sign,b,scaleState,Function.update_of_ne (by decide : 131009≠131017),Function.update_of_ne (by decide : 131009≠131026),
      Function.update_of_ne (by decide : 131009≠131025),Function.update_self,one_mul,raw j hj,(marks j hj).2.2.2.1]
  have signs (j : ℕ) (hj : j<N) : -H≤σ j ∧ σ j≤H:=by have low:=(marks j hj).2.1;have up:=(marks j hj).2.2.1;omega
  have regs : b.registers 131010=(H:ℝ):=by simpa [b,scaleState] using bound
  obtain ⟨u,last,ex,hq,clk,result,frame⟩:=packed_sign_query b rfl bits rows N H M σ H1 radixSize bounds signs dim regs
    height precision zero (by simpa [b,scaleState] using radix) (by simpa [b,scaleState] using width) apart columns signWord biasWords
  have hi : 0<N:=h.dim
  have s0:=marks 0 hi
  have real0 : s.memory (s.indices 131002)=(σ 0:ℝ):=by simpa only [Nat.add_zero] using (raw 0 hi).trans s0.2.2.2.1
  have nom0 : s.memory (s.indices 131023)=(σ 0:ℝ)/den:=by
    exact nom.trans (by simpa only [Nat.add_zero,den] using s0.2.2.2.2)
  have σ0 : σ 0=1 ∨ σ 0= -1:=s0.1
  have sc : b.registers 131017=s.registers 131024/den:=by
    simp only [b,scaleState,Function.update_self,real0,nom0]
    rcases σ0 with eq|eq <;> rw [eq] <;> push_cast <;> ring
  have all:=execute_sequence queryScale query s (scaleState s) last 5 u st halt ex
  have stop:=halted_sequence queryScale query last hq
  refine ⟨_,_,all,stop,by omega,?_,frame⟩
  intro i hi
  change last.memory (b.indices 131014+i)=_
  rw [result i hi,sc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(marks j (Finset.mem_range.mp hj)).2.2.2.2]
  dsimp only [den]
  ring


theorem bank_query_resident {n : ℕ} (f : MachineState) (rawPtr nomPtr : Bool→ℕ) (signs : SignBank n f rawPtr nomPtr)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits rows : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<n,-H≤M i j ∧ M i j≤H) (dim : s.indices 131000=n)
    (hi : s.indices 131011=rows) (kb : s.indices 131012=bits) (zb : s.indices 131022=0)
    (hBind : s.registers 131010=(H:ℝ)) (rd : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (res : Resident bits rows n H M (s.indices 131001) (s.indices 131013) s.memory)
    (colsOut : s.indices 131001+n≤s.indices 131014) (biasOut : s.indices 131013+rows≤s.indices 131014)
    (raw : ∀ j<n,s.memory (s.indices 131002+j)=f.memory (rawPtr side+j))
    (nom : s.memory (s.indices 131023)=f.memory (nomPtr side)) :
    ∃ t g,execute signedQuery t s=some g ∧ Halted signedQuery g ∧ t≤11*n+rows*(7*bits+27)+13 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range n,(s.registers 131024*(M i j:ℝ))*
        f.memory (nomPtr side+j)) ∧
      Resident bits rows n H M (s.indices 131001) (s.indices 131013) g.memory ∧
      (∀ x,(x<s.indices 131014 ∨ s.indices 131014+rows≤x) → g.memory x=s.memory x) := by
  obtain ⟨t,g,ex,h,c,val,frame⟩:=bank_group_query f rawPtr nomPtr signs s pc side bits rows H M H1 radixSize bounds
    dim hBind hi kb zb rd width biasOut res.columns res.biases raw nom
  exact ⟨t,g,ex,h,c,val,res.transport _ colsOut biasOut (fun x hx=>frame x (Or.inl hx)),frame⟩


end NLARootBatch.Packed
end
