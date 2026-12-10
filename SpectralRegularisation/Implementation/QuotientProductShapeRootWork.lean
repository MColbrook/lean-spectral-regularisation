module

public import SpectralRegularisation.Implementation.QuotientProductShapeEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductShapeRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductShapeProgram NLAQuotientProductShapeCalls
open NLAQuotientProductShapeCached NLAQuotientProductShapeEffects
open NLAQuotientProductBFSShape

def shapeClock (h : ℕ) : ℕ := 3*h+9*(h/2)+3*(h%2)+67

theorem chain_execution (s u v : MachineState) (a b : ℕ)
    (ha : execute shapeProgram a s=some u) (hb : execute shapeProgram b u=some v) :
    execute shapeProgram (a+b) s=some v := by
  rw [execute_add,ha,Option.bind_some,hb]

theorem shapeProgram_correct (h arena : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hh : initial.indices 73100=h) (ha : initial.indices 73102=arena) :
    ∃final,execute shapeProgram (shapeClock h) initial=some final ∧
      Halted shapeProgram final ∧ final.pc=address 9 ∧
      Result h arena final ∧ Effect initial final := by
  let a:=prepared 0 1 setupAssignments initial
  have hea:=NLAQuotientProductShapeCalls.setup_execution 0 1 setupAssignments (by decide)
    rfl initial (by simpa [address] using hp)
  have hac:=setup_ready h arena initial hh ha
  have hca : Core h arena a :=
    core_transfer h arena (run setupAssignments initial) a hac.1
      (fun i _=>congrFun (prepared_indices 0 1 setupAssignments initial) i)
  have han : a.indices 62300=h := by
    change (prepared 0 1 setupAssignments initial).indices 62300=h
    rw [prepared_indices]
    exact hac.2
  obtain ⟨b,heb,hbp,hbn,hab,hbhi⟩:=
    power_call 1 2 h (by decide) rfl a rfl han
  have hcb : Core h arena b := core_transfer h arena a b hca (fun i hi=>hbhi i (by
    simp only [CoreKey] at hi;omega))
  let c:=prepared 2 3 countAssignments b
  have hec:=NLAQuotientProductShapeCalls.setup_execution 2 3 countAssignments (by decide)
    rfl b hbp
  have hcc0:=count_ready h arena b hcb hbn
  have hcc : CountData h arena c :=
    count_transfer h arena (run countAssignments b) c hcc0.1
      (fun i _=>congrFun (prepared_indices 2 3 countAssignments b) i)
  have hcn : c.indices 62200=h := by
    change (prepared 2 3 countAssignments b).indices 62200=h
    rw [prepared_indices]
    exact hcc0.2
  obtain ⟨d,hed,hdp,hdq,hdr,hcd,hdhi⟩:=
    half_call 3 4 h (by decide) rfl c rfl hcn
  have hcd0 : CountData h arena d := count_transfer h arena c d hcc (fun i hi=>hdhi i (by
    simp only [CountKey,CoreKey] at hi;omega))
  let e:=prepared 4 5 halfAssignments d
  have hee:=NLAQuotientProductShapeCalls.setup_execution 4 5 halfAssignments (by decide)
    rfl d hdp
  have hce0:=half_ready h arena d hcd0 hdq hdr
  have hce : HalfData h arena e :=
    half_transfer h arena (run halfAssignments d) e hce0.1
      (fun i _=>congrFun (prepared_indices 4 5 halfAssignments d) i)
  have hen : e.indices 62300=h/2 := by
    change (prepared 4 5 halfAssignments d).indices 62300=h/2
    rw [prepared_indices]
    exact hce0.2
  obtain ⟨f,hef,hfp,hfn,hefEffect,hfhi⟩:=
    power_call 5 6 (h/2) (by decide) rfl e rfl hen
  have hcf : HalfData h arena f := half_transfer h arena e f hce (fun i hi=>hfhi i (by
    simp only [HalfKey,CountKey,CoreKey] at hi;omega))
  let g:=prepared 6 7 blockAssignments f
  have heg:=NLAQuotientProductShapeCalls.setup_execution 6 7 blockAssignments (by decide)
    rfl f hfp
  have hcg0:=block_ready h arena f hcf (by simpa [blockCount] using hfn)
  have hcg : BlockData h arena g :=
    block_transfer h arena (run blockAssignments f) g hcg0.1
      (fun i _=>congrFun (prepared_indices 6 7 blockAssignments f) i)
  have hgn : g.indices 62300=h/2+h%2 := by
    change (prepared 6 7 blockAssignments f).indices 62300=h/2+h%2
    rw [prepared_indices]
    exact hcg0.2
  obtain ⟨u,heu,hup,hun,hgu,huhi⟩:=
    power_call 7 8 (h/2+h%2) (by decide) rfl g rfl hgn
  have hcu : BlockData h arena u := block_transfer h arena g u hcg (fun i hi=>huhi i (by
    simp only [BlockKey,HalfKey,CountKey,CoreKey] at hi;omega))
  let final:=prepared 8 9 layoutAssignments u
  have hefinal:=NLAQuotientProductShapeCalls.setup_execution 8 9 layoutAssignments (by decide)
    rfl u hup
  have hcr0:=layout_ready h arena u hcu (by simpa [blockWidth] using hun)
  have hcr : Result h arena final :=
    result_transfer h arena (run layoutAssignments u) final hcr0
      (fun i _=>congrFun (prepared_indices 8 9 layoutAssignments u) i)
  have h01:=chain_execution initial a b _ _ hea heb
  have h02:=chain_execution initial b c _ _ h01 hec
  have h03:=chain_execution initial c d _ _ h02 hed
  have h04:=chain_execution initial d e _ _ h03 hee
  have h05:=chain_execution initial e f _ _ h04 hef
  have h06:=chain_execution initial f g _ _ h05 heg
  have h07:=chain_execution initial g u _ _ h06 heu
  have h08:=chain_execution initial u final _ _ h07 hefinal
  have htime : shapeClock h=
      setupAssignments.length+1+(3*h+6)+(countAssignments.length+1)+(3*(h/2)+7)+
      (halfAssignments.length+1)+(3*(h/2)+6)+(blockAssignments.length+1)+
      (3*(h/2+h%2)+6)+(layoutAssignments.length+1) := by
    simp only [shapeClock,setupAssignments,countAssignments,halfAssignments,blockAssignments,
      layoutAssignments,List.length_cons,List.length_nil]
    omega
  refine ⟨final,?_,program_halted final rfl,rfl,hcr,?_⟩
  · rw [htime]
    exact h08
  · have h0:=prepared_effect 0 1 setupAssignments (Or.inl rfl) initial
    have h2:=prepared_effect 2 3 countAssignments (Or.inr (Or.inl rfl)) b
    have h4:=prepared_effect 4 5 halfAssignments (Or.inr (Or.inr (Or.inl rfl))) d
    have h6:=prepared_effect 6 7 blockAssignments (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) f
    have h8:=prepared_effect 8 9 layoutAssignments (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) u
    exact effect_trans initial u final
      (effect_trans initial g u
        (effect_trans initial f g
          (effect_trans initial e f
            (effect_trans initial d e
              (effect_trans initial c d
                (effect_trans initial b c
                  (effect_trans initial a b h0 hab) h2) hcd) h4) hefEffect) h6) hgu) h8

theorem shapeClock_bound (h : ℕ) : shapeClock h ≤ 100*(h+1) := by
  unfold shapeClock
  omega

end NLAQuotientProductShapeRoot
