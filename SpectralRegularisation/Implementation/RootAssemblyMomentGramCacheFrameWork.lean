module

public import SpectralRegularisation.Implementation.RootBatchResidentMomentProductWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheResidentWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBlockFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
  NLANodewiseQuotient NLARealRegisterFrames

/-- A square product can reuse the same resident precision, matrices and original factor pointers on its next column. -/
theorem gram_product_frame {n b:ℕ} {R:ℕ→ℕ→ℂ} {a f:MachineState} {t:ℕ}
    (pc:a.pc=0) (res:ResidentR a n b n n (gramPlane R))
    (span:a.indices 132790+2*n≤a.indices 31)
    (amp:∀ j<n,‖complexWord a.memory (a.indices 132790+2*j)‖≤16*(n:ℝ)*groupScale b)
    (go:execute residentMomentProduct t a=some f) (halt:Halted residentMomentProduct f):
    (∀ i,i∈gramNatPorts → f.indices i=a.indices i) ∧ (∀ i,i∈gramRealPorts → f.registers i=a.registers i) ∧
    (∀ i : ℕ, 178000 ≤ i → i∉[184100,184101,184102,184103] → f.indices i=a.indices i) ∧
    (∀ i : ℕ, 178000 ≤ i → f.registers i=a.registers i):=by
  obtain ⟨install,hi⟩:=install_r_execute a pc
  let c:MachineState:={installedR a with pc:=0}
  have scene:ComplexGroup c n b n n (gramPlane R):=scene_at (install_r_scene a res span amp)
    ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,le_rfl⟩
  obtain ⟨_,_,_,_,_,start,one,_,_,_⟩:=installed_r_values a
  obtain ⟨u,g,block,hb,_,_,_,_⟩:=packed_block c rfl scene start one
  let d:MachineState:={g with pc:=0}
  obtain ⟨finish,hf,_⟩:=program_correct finishMomentProduct d rfl
  have eq:= (execute_halted_trace_unique _ _ _ _ _ _ go
    (execute_sequence _ _ _ _ _ _ _ install hi (execute_sequence _ _ _ _ _ _ _ block hb finish)) halt
    (halted_sequence _ _ _ (halted_sequence _ _ _ hf))).2
  subst f
  have fi(i:ℕ)(oi:i∉finishMomentProduct.map destination):
      (run finishMomentProduct d).indices i=g.indices i:=by
    apply run_index_outside
    intro z hz hz';exact oi (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  have ci(i:ℕ)(oi:i∉installRArgs.map destination):c.indices i=a.indices i:=by
    change (run installRArgs a).indices i=a.indices i
    apply run_index_outside; intro z hz hz';exact oi (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  have cr(i:ℕ)(h1:i≠132733)(h2:i≠132799):c.registers i=a.registers i:=by
    change (Function.update (Function.update (run installRArgs a).registers 132733 _) 132799 _) i=_
    simp [Function.update,h1,h2,run_reals]
  have ng(i:ℕ)(h:programKeepsIndex packedBlockProgram i):g.indices i=c.indices i:=
    execute_keeps_index _ _ _ _ _ h block
  have hg:=execute_keeps_large_indices _ _ _ _ _ block_high_controls block
  have hr:=execute_keeps_large_reals _ _ _ _ _ block_high_reals block
  have fr(i:ℕ):(run finishMomentProduct d).registers i=g.registers i:=congrFun (run_reals _ _) i
  constructor
  · intro i h
    simp [gramNatPorts] at h
    rcases h with h|h|h|h|h|h|h <;> subst i
    · exact (fi _ (by decide)).trans ((ng _ block_keeps_132701).trans
        ((installed_r_values a).2.1.trans (res.height.trans res.count.symm)))
    · exact (fi 132810 (by decide)).trans ((ng _ block_keeps_132810).trans (ci _ (by decide)))
    · exact (fi 132702 (by decide)).trans ((ng _ block_keeps_132702).trans (ci _ (by decide)))
    · exact (fi 132811 (by decide)).trans ((ng _ block_keeps_132811).trans (ci _ (by decide)))
    · exact (fi 132812 (by decide)).trans ((ng _ block_keeps_132812).trans (ci _ (by decide)))
    · exact (fi 132813 (by decide)).trans ((ng _ block_keeps_132813).trans (ci _ (by decide)))
    · exact (fi 132814 (by decide)).trans ((ng _ block_keeps_132814).trans (ci _ (by decide)))
  constructor
  · intro i h
    simp [gramRealPorts] at h
    rcases h with h|h|h|h <;> subst i <;> exact (fr _).trans ((hr _ (by decide)).trans (cr _ (by decide) (by decide)))
  constructor
  · intro i h h'
    apply (fi i (by simp [finishMomentProduct,destination] at h' ⊢;omega)).trans
    exact (hg _ h).trans (ci i (by simp [installRArgs,destination];omega))
  · intro i h;exact (fr _).trans ((hr _ (by omega)).trans (cr _ (by omega) (by omega)))
end NLARootBatch.MomentConstruction
end
