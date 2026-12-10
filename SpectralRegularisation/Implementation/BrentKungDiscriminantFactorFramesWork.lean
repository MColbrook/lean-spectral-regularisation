module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantReductionWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantFactorFrames
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionCritical

/-- The two resultant calls allocate above all stored factors. This lemma
uses their actual memory/index frames to retain the earlier factor tables. -/
theorem factorTables_of_frame (n psrc qsrc B : ℕ) (p q : Polynomial ℂ) (s t : MachineState)
 (h : FactorTables n psrc qsrc B p q s)
 (hI : ∀ r,33000≤r → r≤33120 → t.indices r=s.indices r)
 (hMem : ∀ x,x<s.indices 33108 → t.memory x=s.memory x) : FactorTables n psrc qsrc B p q t := by
 have hCount:=hI 33120 (by decide) (by decide)
 have hHC:=hI 33100 (by decide) (by decide)
 have hHB:=hI 33101 (by decide) (by decide)
 have hHD:=hI 33109 (by decide) (by decide)
 have hFC:=hI 33102 (by decide) (by decide)
 have hFB:=hI 33103 (by decide) (by decide)
 have hVC:=hI 33104 (by decide) (by decide)
 have hVB:=hI 33105 (by decide) (by decide)
 have hWC:=hI 33106 (by decide) (by decide)
 have hWB:=hI 33107 (by decide) (by decide)
 have hEnd:=hI 33108 (by decide) (by decide)
 have hRead (base count : ℕ) (hs : base+2*count≤s.indices 33108) (i : ℕ) (hi : i<count) :
   readComplex t.memory base i=readComplex s.memory base i :=
   NLAPolynomialPadCopy.readComplex_congr base i (hMem _ (by omega)) (hMem _ (by omega))
 refine ⟨NLABrentKungPencilReductionSetup.inputs_of_frame _ _ _ _ _ _ h.inputs
   (fun r lo hu=>hI r lo (by omega)),hCount.trans h.count,hHC.trans h.hcount,hHD.trans h.hdegree,
   h.hmonic,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro i hi;rw [hHB,hRead _ _ h.hspan i hi];exact h.hwords i hi
 · simpa only [hHB,hEnd] using h.hspan
 · simpa only [hFC] using h.fpositive
 · simpa only [hFC] using h.fsupport
 · intro i hi;rw [hFB,hRead _ _ h.fspan i (by rwa [hFC] at hi)];exact h.fwords i (by rwa [hFC] at hi)
 · simpa only [hFB,hFC,hEnd] using h.fspan
 · simpa only [hVC] using h.vpositive
 · simpa only [hVC] using h.vsupport
 · intro i hi;rw [hVB,hRead _ _ h.vspan i (by rwa [hVC] at hi)];exact h.vwords i (by rwa [hVC] at hi)
 · simpa only [hVB,hVC,hEnd] using h.vspan
 · simpa only [hWC] using h.wpositive
 · simpa only [hWC] using h.wsupport
 · intro i hi;rw [hWB,hRead _ _ h.wspan i (by rwa [hWC] at hi)];exact h.wwords i (by rwa [hWC] at hi)
 · simpa only [hWB,hWC,hEnd] using h.wspan
 · simpa only [hWB] using h.wlower
 · simpa only [hEnd] using h.frontlower

end NLABrentKungDiscriminantFactorFrames
