module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadListedOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureChunkControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def prepareListedFeature:=sequenceProgram (readListedOrdinal 190482 191102) (program featureChunkArgs)
def featurePrepKept (t:ℕ):Prop:=5≤t ∧ t∉[185240,185241,185242] ∧ t∉featureChunkScratch
instance (t:ℕ):Decidable (featurePrepKept t):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem prepare_listed_feature {n:ℕ} (xs:List (Fin n)) (a:MachineState) (pc:a.pc=0)
    (words:StoredOrdinals xs (a.indices 190482) a.memory) (fit:a.indices 191102<xs.length):
    ∃ t f,execute prepareListedFeature t a=some f ∧ Halted prepareListedFeature f ∧
      t≤28+11*Nat.clog 2 (n+1) ∧
      f.indices 191108=a.indices 180012 ∧ f.indices 191109=a.indices 181220 ∧ f.indices 191110=a.indices 183048 ∧
      f.indices 190452=xs[a.indices 191102].val ∧ f.indices 190451=a.indices 191103 ∧ f.indices 180012=a.indices 191105 ∧
      f.indices 190405=a.indices 191100+2*(a.indices 181220*a.indices 191105) ∧ f.memory=a.memory ∧
      (∀ k,featurePrepKept k → f.indices k=a.indices k) ∧ ∀ k,4≤k → f.registers k=a.registers k:=by
  obtain ⟨t,b,label,hb,tc,ord,bm,ix,re⟩:=read_listed_ordinal xs 190482 191102 a pc words fit
  let e:={b with pc:=0}
  obtain ⟨go,hf,_⟩:=program_correct featureChunkArgs e rfl
  obtain ⟨saveN,saveJ,save1,src,col,cnt,dst,fi⟩:=feature_chunk_args e
  have val(k:ℕ)(lo:5≤k)(ok:k∉[185240,185241,185242]):e.indices k=a.indices k:=ix k lo ok
  rw [val 191100 (by decide) (by decide),val 181220 (by decide) (by decide),val 191105 (by decide) (by decide)] at dst
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ label hb go,halted_sequence _ _ _ hf,?_,
    saveN.trans (val _ (by decide) (by decide)),saveJ.trans (val _ (by decide) (by decide)),save1.trans (val _ (by decide) (by decide)),
    src.trans ord,col.trans (val _ (by decide) (by decide)),cnt.trans (val _ (by decide) (by decide)),
    dst,(run_memory _ _).trans bm,fun k ok=>(fi k ok.2.2).trans (val k ok.1 ok.2.1),
    fun k lo=>(congrFun (run_reals featureChunkArgs e) k).trans (re k lo)⟩
  change t+1+11≤_;omega
end NLARootBatch.MomentGeometry
end
