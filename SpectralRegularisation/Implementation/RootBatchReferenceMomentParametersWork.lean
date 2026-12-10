module

public import SpectralRegularisation.Implementation.RootBatchReferenceTauInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def prepareMomentParameters:=sequenceProgram (program tauInputs) (sequenceProgram gridLogProgram
  (sequenceProgram (program binarySizeInputs) (sequenceProgram gridLogProgram (program saveMomentParameters))))

theorem prepare_moment_parameters (a:MachineState) (pc:a.pc=0) (n:ℕ) (dim:a.indices 180000=n):
    ∃ t f,execute prepareMomentParameters t a=some f ∧ Halted prepareMomentParameters f ∧
      t≤8*Nat.clog 2 (2*n)+40 ∧ f.indices 185151=spatialCutoff n ∧
      f.indices 186203=momentPrecision (spatialCutoff n) n ∧ f.indices 190379=taylorDepth (spatialCutoff n) n ∧
      f.indices 190302=spatialCutoff n+14 ∧ f.indices 190378=Nat.clog 2 (2*n) ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ j,j∉[185151,186203,190302] → (j<190377 ∨ 190389<j) → f.indices j=a.indices j:=by
  obtain ⟨e0,h0,_⟩:=program_correct tauInputs a pc
  let a1:={run tauInputs a with pc:=0}
  obtain ⟨N,B,n1,m1,r1,i1⟩:=start_tau_inputs a n dim
  obtain ⟨a2,e2,h2,exponent,_,power,m2,r2,i2⟩:=execute_grid_log a1 rfl (2^192) (n^23) B N (by decide)
  let a3:={a2 with pc:=0}
  have n3:a3.indices 180000=n:=(i2 _ (by decide)).trans n1
  obtain ⟨e3,h3,_⟩:=program_correct binarySizeInputs a3 rfl
  obtain ⟨tau,exp,w3,base,m3,r3,i3⟩:=binary_size_inputs a3 n n3 power exponent
  let a4:={run binarySizeInputs a3 with pc:=0}
  obtain ⟨e,g4,h4,logSize,_,_,m4,r4,i4⟩:=execute_grid_log a4 rfl 2 (2*n) base w3 (by decide)
  let a5:={e with pc:=0}
  have tau5:a5.indices 185151=spatialCutoff n:=(i4 _ (by decide)).trans tau
  obtain ⟨save,hh,_⟩:=program_correct saveMomentParameters a5 rfl
  obtain ⟨p,s,T,g,t5,m5,r5,i5⟩:=installed_moment_parameters a5 n logSize tau5
  have run4:=execute_sequence _ _ _ _ _ _ _ g4 h4 save
  have run3:=execute_sequence _ _ _ _ _ _ _ e3 h3 run4
  have run2:=execute_sequence _ _ _ _ _ _ _ e2 h2 run3
  have whole:=execute_sequence _ _ _ _ _ _ _ e0 h0 run2
  refine ⟨_,_,whole,halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hh))),
    ?_,t5,p,s,T,g,m5.trans (m4.trans (m3.trans (m2.trans m1))),r5.trans (r4.trans (r3.trans (r2.trans r1))),?_⟩
  · change 8+1+(4*tauExponent n+5+1+(5+1+(4*Nat.clog 2 (2*n)+5+1+13)))≤_
    have h:=tau_exponent_cost n;omega
  · intro j keep out
    have n185:j≠185151:=by intro eq;subst j;exact keep (by decide)
    have n186:j≠186203:=by intro eq;subst j;exact keep (by decide)
    have n190:j≠190302:=by intro eq;subst j;exact keep (by decide)
    have first:=i1 j (by omega)
    have next:=i2 j (by omega)
    have mid:=i3 j (by simp;omega)
    have again:=i4 j (by omega)
    have last:=i5 j (by simp;omega)
    exact last.trans (again.trans (mid.trans (next.trans first)))

end NLARootBatch.MomentGeometry
end
