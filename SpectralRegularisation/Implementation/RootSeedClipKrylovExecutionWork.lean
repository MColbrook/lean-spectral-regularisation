module

public import SpectralRegularisation.Implementation.RootSeedClipKrylovProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClipKrylov
open DeterministicSpectralRegularisation NLARootSeedStages

theorem clipKrylovProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hL : NLARootSeedKrylovMachine.Layout s) :
    ∃t f, execute clipKrylovProgram t s=some f ∧ Halted clipKrylovProgram f ∧
      t ≤ 220*(s.indices 0+1)^3 ∧ Output s f := by
  obtain ⟨tc,c,heC,hhC,htC,hoC,hHC⟩:=NLARootSeedClippingMachine.clipProgram_matrix_correct s hpc
  have h0:=hoC.indices 0 (Or.inl (by omega))
  have h15:=hoC.indices 15 (Or.inl (by omega))
  have h16:=hoC.indices 16 (Or.inl (by omega))
  have h17:=hoC.indices 17 (Or.inl (by omega))
  have h18:=hoC.indices 18 (Or.inl (by omega))
  have h19:=hoC.indices 19 (Or.inl (by omega))
  have hLC0:=layout_after_clip hL hoC
  have hLC : NLARootSeedKrylovMachine.Layout {c with pc:=0}:=⟨hLC0.count,hLC0.hk,hLC0.kw,hLC0.wx,hLC0.xy⟩
  obtain ⟨tk,k,heK,hhK,htK,hoK,hKHRaw,hKBRaw,hKVRaw⟩:=krylov_correct_fixed {c with pc:=0} h0 rfl hLC
  have hKH : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) k.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) c.memory :=by
    simpa only [h15] using hKHRaw
  have hKB : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) k.memory=
      NLARootSeedKrylov.krylovMatrix (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) c.memory) :=by
    simpa only [h15,h16] using hKBRaw
  have hKV : ∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex k.memory (s.indices 18) row.val=
      NLARootSeedKrylov.krylovVector (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) c.memory) (s.indices 0) row :=by
    simpa only [h15,h18] using hKVRaw
  rw [matrixWords_agree,matrixWords_agree] at hHC
  have hNil : StageRuns [] {k with pc:=0} 0 {k with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h2:=prepend_runs heK hhK hNil
  have h1:=prepend_runs heC hhC h2
  let f:=shiftedFinal sources {k with pc:=0}
  have hRuns : StageRuns sources s (tc+1+tk+1) f:=by
    simpa only [sources,f,shiftedFinal,List.foldr_cons,List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields sources {k with pc:=0}
  have hTickK : tk ≤ 200*(s.indices 0+1)^3:=by simpa only [h0] using htK
  refine ⟨tc+1+tk+1,f,stages_execute hRuns,stages_halted hRuns,clipKrylov_clock_bound _ _ _ htC hTickK,?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans (hoK.count.trans h0)
  · exact (congrFun hEnd.2.2 15).trans (hoK.hbase.trans h15)
  · exact (congrFun hEnd.2.2 16).trans (hoK.kbase.trans h16)
  · exact (congrFun hEnd.2.2 17).trans (hoK.wbase.trans h17)
  · exact (congrFun hEnd.2.2 18).trans (hoK.xbase.trans h18)
  · exact (congrFun hEnd.2.2 19).trans (hoK.ybase.trans h19)
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15)) hEnd.1).trans (hKH.trans hHC)
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16)) hEnd.1).trans
      (hKB.trans (congrArg NLARootSeedKrylov.krylovMatrix hHC))
  · intro row
    exact (congrArg (fun m => NLAPolynomialDegree.readComplex m (s.indices 18) row.val) hEnd.1).trans
      ((hKV row).trans (congrArg (fun H => NLARootSeedKrylov.krylovVector H (s.indices 0) row) hHC))
  · intro addr hH hK hW hX hY
    exact (congrFun hEnd.1 addr).trans ((hoK.outside addr
      (by simpa only [h0,h16] using hK) (by simpa only [h0,h17] using hW)
      (by simpa only [h0,h18] using hX) (by simpa only [h0,h19] using hY)).trans (hoC.span_frame addr hH))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((hoK.indices i hi).trans (hoC.indices i (Or.inr (by omega))))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((hoK.reals r hr).trans (hoC.reals r (by omega)))

end NLARootSeedClipKrylov
end
