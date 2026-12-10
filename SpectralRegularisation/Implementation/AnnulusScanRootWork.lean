module

/- Raw ordinary interval words to an actual, charged empty-annulus search.
   The mathematical power expression below specifies outputs, not opcodes. -/
public import SpectralRegularisation.Implementation.AnnulusScanLoopWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanRoot
open DeterministicSpectralRegularisation NLAAnnulusScanMachine NLAAnnulusScanLogic
  NLAAnnulusScanRepresentation NLAAnnulusScanCompletion NLAAnnulusScanLoop
  NLAAnnulusInterval NLAAnnulusNumerics NLARootRadiusNumerics

theorem scanProgram_correct (m left right : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U : Fin m → ℝ) (hMono : Monotone L)
    (hWidth : ∀ t, U t ≤ (1+relativeRadiusError m)*eta ∨ U t ≤ (1+4*relativeRadiusError m)*L t)
    (s : MachineState) (hpc : s.pc=0) (hCount : s.indices 0=m)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hEta : s.registers 0=eta) (hPsi : s.registers 5=psi m)
    (hLWords : ∀ t : Fin m, s.memory (left+t.val)=L t)
    (hUWords : ∀ t : Fin m, s.memory (right+t.val)=U t) :
    ∃ ticks final k j, execute scanProgram ticks s=some final ∧ Halted scanProgram final ∧
      ticks ≤ 11*m+16 ∧ CompleteRep m left right k j eta L U s final := by
  have hSetup := setup_execute s hpc
  have hRep := setup_rep m left right eta s hCount hLeft hRight hEta hPsi
  have hFrame := setup_frames s
  obtain ⟨ticks,final,k,j,hRun,hTime,hOut⟩ := scan_loop m m left right 0 0 hm eta he L U hMono hWidth
    (setupState s) hRep (by omega) (by omega) (by omega)
    (by intro t;rw [hFrame.1];exact hLWords t) (by intro t;rw [hFrame.1];exact hUWords t)
    (by intro t ht;omega)
  refine ⟨9+ticks,final,k,j,?_,halted final hOut.pc,by omega,?_⟩
  · rw [execute_add,hSetup,Option.bind_some]
    exact hRun
  · exact complete_frame_trans m left right k j eta L U s (setupState s) final hOut
      hFrame.1 hFrame.2.1 hFrame.2.2

theorem scanProgram_in_caller (before after : Program) (stop : Instruction)
    (m left right : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U : Fin m → ℝ) (hMono : Monotone L)
    (hWidth : ∀ t, U t ≤ (1+relativeRadiusError m)*eta ∨ U t ≤ (1+4*relativeRadiusError m)*L t)
    (s : MachineState) (hpc : s.pc=before.length) (hCount : s.indices 0=m)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hEta : s.registers 0=eta) (hPsi : s.registers 5=psi m)
    (hLWords : ∀ t : Fin m, s.memory (left+t.val)=L t)
    (hUWords : ∀ t : Fin m, s.memory (right+t.val)=U t) :
    ∃ ticks final k j,
      execute (embedProgram before scanProgram after stop) ticks s=some final ∧
      (embedProgram before scanProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+21 ∧ ticks ≤ 11*m+16 ∧
      CompleteRep m left right k j eta L U s {final with pc:=21} := by
  obtain ⟨ticks,result,hk,hj,heRun,hh,ht,hOut⟩ :=
    scanProgram_correct m left right hm eta he L U hMono hWidth {s with pc:=0} rfl
      hCount hLeft hRight hEta hPsi hLWords hUWords
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hRun := embedProgram_execute before scanProgram after stop ticks {s with pc:=0} result heRun
  rw [hStart] at hRun
  refine ⟨ticks,relocateState before.length result,hk,hj,hRun,
    embedProgram_halt_target before scanProgram after stop result hh,?_,ht,?_⟩
  · change before.length+result.pc=before.length+21
    rw [hOut.pc]
  · have hFinal : {relocateState before.length result with pc:=21}=result := by
      change {result with pc:=21}=result
      rw [←hOut.pc]
    rw [hFinal]
    exact {hOut with memory:=hOut.memory,indices:=hOut.indices,registers:=hOut.registers}

end NLAAnnulusScanRoot
end
