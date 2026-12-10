module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1150000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Packed NLABalancedRecoveryStageSequence
def fetchGramRecord (side:Bool):=sequenceProgram (program (routeCellRecord side))
  (sequenceProgram (decodeFields liveCellFields) (readRealField 8 132817))

theorem fetch_gram_record (side:Bool)(a:MachineState)(pc:a.pc=0)(q:ℕ→ℕ)
   (nums:∀x∈liveCellFields,a.memory (recordOf side a+x.1)=(q x.1:ℝ)):
    ∃ t f,execute (fetchGramRecord side) t a=some f ∧ Halted (fetchGramRecord side) f ∧
      t≤(liveCellFields.map (fieldClock q)).sum+12 ∧
      (∀ x∈liveCellFields,f.indices x.2=q x.1) ∧ f.registers 132817=a.memory (recordOf side a+8) ∧
      f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧
      (∀ i,132700≤ i → i∉liveCellFields.map Prod.snd → i∉[133005,190527,190528,190529] → f.indices i=a.indices i) ∧
      (∀ i,132700≤ i → i≠132817 → f.registers i=a.registers i):=by
  obtain ⟨route,hr,addr,_,mem,regs,keep⟩:=route_cell_record side a pc
  let a0:MachineState:={run (routeCellRecord side) a with pc:=0}
  have aw:∀x∈liveCellFields,a0.memory (a0.indices 133005+x.1)=(q x.1:ℝ):=by
    intro x hx;change (run (routeCellRecord side) a).memory ((run (routeCellRecord side) a).indices 133005+x.1)=_;rw [addr,mem];exact nums x hx
  obtain ⟨u,b,dec,hb,time,read,memB,bidx,breal,bt⟩:=decode_directory_fields liveCellFields a0 rfl q (by decide +kernel) (by decide +kernel) aw
  let b0:MachineState:={b with pc:=0}
  obtain ⟨f,stage,hf,place,fmem,fi,fr,ft⟩:=transfer_real_field b0 rfl 8 132817
  have ptr:b0.indices 133005=recordOf side a:=(bidx _ (by decide) (by decide)).trans addr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ route hr (execute_sequence _ _ _ _ _ _ _ dec hb stage),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,fmem.trans (memB.trans mem),
    ft.trans (bt.trans (keep 31 (by decide))),?_,?_⟩
  · change 6+1+(u+1+4)≤_;omega
  · intro x hx;have valid:∀x∈liveCellFields,132700≤x.2:=by decide +kernel
    exact (fi _ (valid x hx)).trans (read x hx)
  · rw [ptr] at place
    exact place.trans (congrFun (memB.trans mem) _)
  · intro i hi off no;exact (fi _ hi).trans ((bidx _ hi off).trans (keep i no))
  · intro i hi no;exact (fr _ no).trans ((breal i hi).trans (congrFun regs i))
end NLARootBatch.MomentConstruction
end
