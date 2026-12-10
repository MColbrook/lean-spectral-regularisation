module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonDiagonalStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
theorem advance_singleton_diagonal {a s : MachineState} {k j : ℕ}
    (inv : SingletonDiagonalPrefix a k j s) (less : j<k) (dimension : a.indices 192407=k)
    (room : a.indices 192530+2*k^2≤a.indices 192100) :
    ∃ f,execute singletonDiagonalStep 23 {s with pc:=0}=some f ∧ Halted singletonDiagonalStep f ∧
      SingletonDiagonalPrefix a k (j+1) f := by
  let s0:={s with pc:=0}
  have now : SingletonDiagonalPrefix a k j s0:=⟨inv.count,inv.indices,inv.registers,inv.done,inv.unchanged⟩
  obtain ⟨z,write,hz,data,mem,zi,zr⟩:=write_singleton_diagonal s0 rfl
  let z0:={z with pc:=0}
  obtain ⟨advance,ha,_⟩:=program_correct advanceSingletonDiagonal z0 rfl
  let f:=relocateState writeSingletonDiagonal.length (run advanceSingletonDiagonal z0)
  have fm:f.memory=z.memory:=run_memory _ _
  have counter:z.indices 192501=j:=(zi 192501 (by decide)).trans now.count
  have ex:execute singletonDiagonalStep 23 s0=some f:=execute_sequence _ _ _ _ _ _ _ write hz advance
  obtain ⟨ix,re⟩:=singleton_diagonal_step_frames ex
  have frame (x : ℕ) (h0 : x≠singletonDiagonalAddressFor a j) (h1 : x≠singletonDiagonalAddressFor a j+1) :
      f.memory x=s0.memory x := by
    exact (congrFun fm x).trans (mem x (by simpa only [now.address] using h0) (by simpa only [now.address] using h1))
  have oldRead : NLAPolynomialDegree.readComplex s0.memory (a.indices 192530+2*(j*k+j)) 0=
      NLAPolynomialDegree.readComplex a.memory (a.indices 192530) (j*k+j) := by
    have rows:=Nat.mul_le_mul_right k (show j+1≤k by omega)
    rw [Nat.add_mul,Nat.one_mul] at rows
    have bank:=room
    rw [pow_two] at bank
    have r0:=now.frozen (a.indices 192530+2*(j*k+j)) (by omega)
    have r1:=now.frozen (a.indices 192530+2*(j*k+j)+1) (by omega)
    simp only [Nat.add_assoc] at r1
    simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc,r0,r1]
  have stored : NLAPolynomialDegree.readComplex f.memory (singletonDiagonalAddressFor a j) 0=
      (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (a.indices 192530) (j*k+j) := by
    rw [fm]
    rw [now.address,now.source dimension,oldRead,now.registers 192520 (by decide +kernel)] at data
    exact data
  refine ⟨f,ex,halted_sequence _ _ _ ha,?_⟩
  constructor
  · change (run advanceSingletonDiagonal z0).indices 192501=j+1
    simp [advanceSingletonDiagonal,run,applyAssignment,destination,value,z0,counter]
  · intro t outside;exact (ix t outside).trans (now.indices t outside)
  · intro t outside;exact (re t outside).trans (now.registers t outside)
  · intro i used
    by_cases current : i=j
    · subst i;exact stored
    · have old:i<j:=by omega
      have apart:=singleton_diagonal_addresses_separated a i j old
      have r0:=frame (singletonDiagonalAddressFor a i) (by omega) (by omega)
      have r1:=frame (singletonDiagonalAddressFor a i+1) (by omega) (by omega)
      have same : NLAPolynomialDegree.readComplex f.memory (singletonDiagonalAddressFor a i) 0=
          NLAPolynomialDegree.readComplex s0.memory (singletonDiagonalAddressFor a i) 0 := by
        simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,r0,r1]
      exact same.trans (now.done i old)
  · intro x away
    exact (frame x (away j (by omega)).1 (away j (by omega)).2).trans
      (now.unchanged x (fun i hi=>away i (by omega)))
#print axioms advance_singleton_diagonal
end NLARootBatch.MomentConstruction
end
