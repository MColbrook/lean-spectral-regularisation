module

public import SpectralRegularisation.Implementation.BalancedRecoveryDepthCallsWork

@[expose] public section

/-! Whole ordinary coefficient-bit-to-depth execution. Every ceil-log value
and constant/metadata write is computed by the same fixed49-entry code.
There is no supplied precision, logarithm, K, power or future call trace. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryDepthExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryDepthProgram NLABalancedRecoveryDepthData NLABalancedRecoveryDepthCalls

theorem depthProgram_correct (m b source B : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B) :
    let bits:=b+40*m+40+Nat.clog 2 (m+1)
    let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
    ∃ final,execute depthProgram
        (3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*Nat.clog 2 Q+42) s=some final ∧
      Halted depthProgram final ∧ final.pc=address 7 ∧ Cache m b source B final ∧
      final.indices 32019=bits ∧ final.indices 32001=Nat.clog 2 Q ∧
      final.indices 32012=2^(final.indices 32001) ∧ Q≤final.indices 32012 ∧
      0<final.indices 32012 ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r,r∉indexScratch → final.indices r=s.indices r) := by
  dsimp only
  let bits:=b+40*m+40+Nat.clog 2 (m+1)
  let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
  let a:=prepared 0 firstAssignments s
  have hFirst : execute depthProgram 7 s=some a :=
    prepared_execute 0 firstAssignments (by decide) rfl s (by simpa [address] using hpc)
  have hA:=first_values m b source B s hM hBits hSource hB
  obtain ⟨u1,hCall1,hPC1,hCache1,hLog1,hPower1,hQ1,hMem1,hReal1,hIndex1⟩:=
    ceil_call 1 (m+1) m b source B (by decide) rfl a rfl hA.2 hA.1
  let c2:=prepared 2 secondAssignments u1
  have hSecond : execute depthProgram 7 u1=some c2 :=
    prepared_execute 2 secondAssignments (by decide) rfl u1 hPC1
  have hC2:=second_values u1 hCache1 hLog1
  obtain ⟨u2,hCall2,hPC2,hCache2,hLog2,hPower2,hQ2,hMem2,hReal2,hIndex2⟩:=
    ceil_call 3 (2*m) m b source B (by decide) rfl c2 rfl hC2.2.2 hC2.1
  have hBits2 : u2.indices 32019=bits :=
    (hIndex2 32019 (by decide) (by decide) (by decide) (by decide)).trans hC2.2.1
  let c3:=prepared 4 thirdAssignments u2
  have hThird : execute depthProgram 7 u2=some c3 :=
    prepared_execute 4 thirdAssignments (by decide) rfl u2 hPC2
  have hC3:=third_values u2 hCache2 hBits2 hLog2
  obtain ⟨u3,hCall3,hPC3,hCache3,hLog3,hPower3,hQ3,hMem3,hReal3,hIndex3⟩:=
    ceil_call 5 Q m b source B (by decide) rfl c3 rfl hC3.2 hC3.1
  let final:=prepared 6 finalAssignments u3
  have hFinal : execute depthProgram 3 u3=some final :=
    prepared_execute 6 finalAssignments (by decide) rfl u3 hPC3
  have hValues:=final_values u3 hCache3 hLog3 hPower3
  have hBits3 : c3.indices 32019=bits := by
    change (run thirdAssignments {u2 with pc:=0}).indices 32019=bits
    simpa [thirdAssignments,run,applyAssignment,destination] using hBits2
  have hBits4 : u3.indices 32019=bits :=
    (hIndex3 32019 (by decide) (by decide) (by decide) (by decide)).trans hBits3
  have hFinalBits : final.indices 32019=bits := by
    change (run finalAssignments {u3 with pc:=0}).indices 32019=bits
    simpa [finalAssignments,run,applyAssignment,destination] using hBits4
  have h01:=NLAScalarTrialSelector.execute_trans _ _ _ s a u1 hFirst hCall1
  have h02:=NLAScalarTrialSelector.execute_trans _ _ _ s u1 c2 h01 hSecond
  have h03:=NLAScalarTrialSelector.execute_trans _ _ _ s c2 u2 h02 hCall2
  have h04:=NLAScalarTrialSelector.execute_trans _ _ _ s u2 c3 h03 hThird
  have h05:=NLAScalarTrialSelector.execute_trans _ _ _ s c3 u3 h04 hCall3
  have hAll:=NLAScalarTrialSelector.execute_trans _ _ _ s u3 final h05 hFinal
  have hFinalPower : final.indices 32012=2^(final.indices 32001) := by
    rw [hValues.2.1]
    exact hValues.2.2
  refine ⟨final,?_,program_halted final rfl,rfl,hValues.1,hFinalBits,hValues.2.1,
    hFinalPower,?_,?_,?_,?_,?_⟩
  · have hFuel : 7+(3*Nat.clog 2 (m+1)+6)+7+(3*Nat.clog 2 (2*m)+6)+7+
        (3*Nat.clog 2 Q+6)+3=
        3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*Nat.clog 2 Q+42 := by omega
    rw [hFuel] at hAll
    exact hAll
  · rw [hValues.2.2]
    exact Nat.le_pow_clog (by decide : 1<(2:ℕ)) Q
  · rw [hValues.2.2]
    positivity
  · exact (prepared_memory 6 finalAssignments u3).trans (hMem3.trans
      ((prepared_memory 4 thirdAssignments u2).trans (hMem2.trans
      ((prepared_memory 2 secondAssignments u1).trans (hMem1.trans
      (prepared_memory 0 firstAssignments s))))))
  · exact (prepared_reals 6 finalAssignments u3).trans (hReal3.trans
      ((prepared_reals 4 thirdAssignments u2).trans (hReal2.trans
      ((prepared_reals 2 secondAssignments u1).trans (hReal1.trans
      (prepared_reals 0 firstAssignments s))))))
  · intro r hOutside
    have h100 : r≠100:=by intro h;subst r;simp [indexScratch] at hOutside
    have h102 : r≠102:=by intro h;subst r;simp [indexScratch] at hOutside
    have h103 : r≠103:=by intro h;subst r;simp [indexScratch] at hOutside
    have h104 : r≠104:=by intro h;subst r;simp [indexScratch] at hOutside
    have hDest1 : ∀ a∈firstAssignments,destination a∈indexScratch := by
      intro a ha;simp [firstAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination,indexScratch]
    have hDest2 : ∀ a∈secondAssignments,destination a∈indexScratch := by
      intro a ha;simp [secondAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination,indexScratch]
    have hDest3 : ∀ a∈thirdAssignments,destination a∈indexScratch := by
      intro a ha;simp [thirdAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination,indexScratch]
    have hDest4 : ∀ a∈finalAssignments,destination a∈indexScratch := by
      intro a ha;simp [finalAssignments] at ha
      rcases ha with rfl|rfl <;> simp [destination,indexScratch]
    exact (prepared_index_frame 6 finalAssignments u3 hDest4 r hOutside).trans
      ((hIndex3 r h100 h102 h103 h104).trans
      ((prepared_index_frame 4 thirdAssignments u2 hDest3 r hOutside).trans
      ((hIndex2 r h100 h102 h103 h104).trans
      ((prepared_index_frame 2 secondAssignments u1 hDest2 r hOutside).trans
      ((hIndex1 r h100 h102 h103 h104).trans
      (prepared_index_frame 0 firstAssignments s hDest1 r hOutside))))))

end NLABalancedRecoveryDepthExecution
end
