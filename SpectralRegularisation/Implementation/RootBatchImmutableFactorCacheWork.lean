module

public import SpectralRegularisation.Implementation.RootBatchFactorDirectoryAddressFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramSourceFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIntegerGramSourceFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLANaturalIndexCode
def atFactorDimension (n:ℕ)(a:MachineState):MachineState:={a with indices:=Function.update a.indices 178100 n}
abbrev CachedReferenceFactors {n:ℕ}(levels:Fin n→ℕ)(X W:CMatrix n)(a:MachineState)
    (Q R U V:CMatrix n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):Prop:=
  ReferenceFactorDirectory levels X W (atFactorDimension n a) Q R U V q raw
theorem with_factor_order {n:ℕ}{s:MachineState}(dim:s.indices 178100=n):atFactorDimension n s=s:=by
  have ix:Function.update s.indices 178100 n=s.indices:=by rw [←dim];exact Function.update_eq_self _ _
  simp [atFactorDimension,ix]
def factorCachePorts:List ℕ:=[180012,180013,183040,183041,183049]
theorem cached_factors_after_prefix {n:ℕ}{lv:Fin n→ℕ}{X W Q R U V:CMatrix n}{s f:MachineState}
    {q:Bool→ℕ→ℕ}{raw:Bool→ℕ→ℕ→ℂ}(h:CachedReferenceFactors lv X W s Q R U V q raw)
    (ports:∀i∈factorCachePorts,f.indices i=s.indices i)(up:s.indices 31≤f.indices 31)
    (mem:∀i,i<s.indices 31 → f.memory i=s.memory i):CachedReferenceFactors lv X W f Q R U V q raw:=by
  apply h.update_words
  · intro i hi
    by_cases e:i=178100
    · subst i;simp [atFactorDimension]
    · simp only [atFactorDimension, Function.update_of_ne e];apply ports
      simp only [factorAddressPorts,factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  · simpa [atFactorDimension] using up
  · intro i hi _;exact mem i (by simpa [atFactorDimension] using hi)
theorem observed_keeps_factor_cache {a f:MachineState}{t:ℕ}(go:execute observedGramProgram t a=some f)(i:ℕ)(hi:i∈factorCachePorts):f.indices i=a.indices i:=by
  have h:avoidsIndexSet observedGramProgram factorCachePorts.contains:=by unfold avoidsIndexSet factorCachePorts;decide +kernel
  exact index_set_frame _ _ h go (by simpa using hi)
theorem integers_keep_factor_cache {a f:MachineState}{t:ℕ}(go:execute quantizeBothGrams t a=some f)(i:ℕ)(hi:i∈factorCachePorts):f.indices i=a.indices i:=by
  have h:avoidsIndexSet quantizeBothGrams factorCachePorts.contains:=by unfold avoidsIndexSet factorCachePorts;decide +kernel
  exact index_set_frame _ _ h go (by simpa using hi)
end NLARootBatch.ReferenceStarter
end
