module

public import SpectralRegularisation.Implementation.RootAssemblyFirstPublicPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyFirstPublicOutput

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement
  NLARootLiteralFirstSelection NLARootAssemblyFirstPublicPrefix NLARootAssemblyFirstPublicLayout
  NLARootAssemblyFirstReturn NLARootAssemblyFirstStop NLARootFinalStoredOutput
open scoped Matrix.Norms.L2Operator

def endPc (prefixCode suffixCode : Program) : ℕ :=
  (([prefixCode,suffixCode] : List Program).map List.length).sum

def combined (prefixCode suffixCode : Program) : Program :=
  chainCode [prefixCode,suffixCode] 0 (endPc prefixCode suffixCode)++[.halt]

/-- On every admissible original input one fixed machine halts within the
stated full time bound and returns the six qualitative clauses with a
strict quarter-radius perturbation. When the actual prepended selector
reports zero violations or a terminal successful return, the same final
decoded output also satisfies the full numerical ratio. Both parts of the
physical execution, including the last cubic packing pass, are identified. -/
theorem actual_output :
    ∃ (prefixCode suffixCode : Program) (K D : ℝ), 0<K ∧ 0<D ∧
      ∀ n : ℕ, 2≤n → ∀ A : CMatrix n, ‖A‖≤1 → ∀ δ : ℝ, 0<δ → δ<1/2 →
        ∃ (u v : ℕ) (ready last : MachineState),
          execute prefixCode u (initialState n A δ)=some ready ∧ Halted prefixCode ready ∧
          execute suffixCode v {ready with pc:=0}=some last ∧ Halted suffixCode last ∧
          let code:=combined prefixCode suffixCode
          let total:=u+1+(v+1+0)
          let final:={last with pc:=endPc prefixCode suffixCode}
          let o:=decodeOutput n final.memory
          execute code total (initialState n A δ)=some final ∧ Halted code final ∧
          (v:ℝ) ≤ D*(n:ℝ)^3 ∧ (total:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
          ‖o.perturbation‖<δ/4 ∧ Function.Injective o.eigenvalues ∧
          o.eigenbasis*o.inverseEigenbasis=1 ∧ o.inverseEigenbasis*o.eigenbasis=1 ∧
          A+o.perturbation=o.eigenbasis*Matrix.diagonal o.eigenvalues*o.inverseEigenbasis ∧
          0<spectralGap (A+o.perturbation) ∧
          ((ready.indices 28=0 ∨ (n<1048576 ∧ ready.indices 29=0)) →
            eigenbasisConditionNumber (A+o.perturbation)/spectralGap (A+o.perturbation)
              ≤ (2:ℝ)^100*((n:ℝ)/δ)^(20/3:ℝ)) := by
  obtain ⟨seed,first,C,hC,starts⟩ := actual_prefix
  let pre := fixedProgram first
  obtain ⟨suffix,D,hD,pack⟩ := exists_output_program
  refine ⟨pre,suffix,C+D+2,D,by positivity,hD,?_⟩
  intro n hn A hA δ hd hh
  obtain ⟨u,_,ready,sel,p,ep,hp,hcu,_,_,src⟩ := starts n hn A hA δ hd hh
  let g := layout n ready
  have lg : Layout.input {ready with pc:=0}=g := by simp only [Layout.input,g,layout,src.dimension]
  obtain ⟨v,last,es,hs,hcv,pert,values,basis,inv⟩ := pack {ready with pc:=0} g rfl lg src.live (by change 1≤n;omega)
  refine ⟨u,v,ready,last,ep,hp,es,hs,?_⟩
  intro code total final o
  let kernels : List Program := [pre,suffix]
  have trace : ChainExecution kernels (initialState n A δ) total last :=
    .cons _ _ _ ready last u _ ep hp (.cons _ [] ready last last v 0 es hs (.nil last))
  have he := NLARootChargedChainEndpoint.chain_executes kernels (endPc pre suffix) (by simp [kernels])
    (initialState n A δ) last total rfl trace
  have halt : Halted code final := by
    have h:=instruction_at_prefix (chainCode kernels 0 (endPc pre suffix)) [] .halt
    rw [chainCode_length] at h
    exact h
  have hz : o.eigenvalues=nodes n sel := values.trans src.z
  have hx : o.eigenbasis=matrix n sel 120002 := basis.trans src.x
  have hw : o.inverseEigenbasis=matrix n sel 120003 := inv.trans src.inv
  have hec : o.perturbation = matrix n sel 120001 - A := by
    change o.perturbation=
      readMatrix ready.memory (ready.indices 16) n*
        Matrix.diagonal (fun i : Fin n=>NLAPolynomialDegree.readComplex ready.memory (ready.indices 18) i.val)*
        readMatrix ready.memory (ready.indices 17) n-readMatrix ready.memory (ready.indices 15) n at pert
    rw [pert,src.x,src.inv,src.z,src.input,←src.selected.reference.diagonalization]
  have hB : A+o.perturbation=matrix n sel 120001 := by rw [hec]; abel
  have hgap := spectralGap_is_positive_minimum hn _ _ _ _ src.selected.reference.inverse.2
    src.selected.reference.diagonalization src.selected.reference.injective
  have logpow := log_factor hn hd hh
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn3 : 1≤(n:ℝ)^3 := one_le_pow₀ hn'
  have hvc : (v:ℝ)≤D*(n:ℝ)^3 := hcv
  have hvlog := le_mul_of_one_le_right (show 0≤D*(n:ℝ)^3 by positivity) logpow
  have hu2 : 2≤2*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 := by
    calc (2:ℝ) ≤ 2*(n:ℝ)^3 := by linarith
         _ ≤ _ := le_mul_of_one_le_right (by positivity) logpow
  have clock : (total:ℝ)≤(C+D+2)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 := by
    dsimp only [total]
    push_cast
    linarith only [hcu,hvc.trans hvlog,hu2]
  refine ⟨he,halt,hvc,clock,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hec];exact src.selected.reference.error
  · rw [hz];exact src.selected.reference.injective
  · rw [hx,hw];exact src.selected.reference.inverse.1
  · rw [hx,hw];exact src.selected.reference.inverse.2
  · rw [hB,hx,hz,hw];exact src.selected.reference.diagonalization
  · rw [hB];exact hgap.1
  · intro hbranch
    rw [hB]
    apply all_retained_ratio src.selected hn
    intro i
    unfold scoreWord
    rw [(src.selected.selector_words i).2.1,Complex.ofReal_re]
    rcases hbranch with hb | ⟨hsmall,hflag⟩
    · exact bad_zero_all sel (src.selected.bad.symm.trans (src.bad.symm.trans hb)) i
        (src.selected.reference.dimension ▸ i.isLt)
    · rw [src.selected.threshold]
      simpa [hsmall] using src.selected.terminal_return hsmall (src.flag.symm.trans hflag) i

end NLARootAssemblyFirstPublicOutput
end
