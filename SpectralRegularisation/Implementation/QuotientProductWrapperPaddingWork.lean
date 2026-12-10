module

public import SpectralRegularisation.Implementation.QuotientProductWrapperEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperPadding
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperCached NLAQuotientProductWrapperGeometry
open NLAQuotientProductWrapperEffects NLAQuotientProductWrapperKernels

theorem begin_positive (P a b out : ℕ) (s : MachineState) (hpos : 0<P)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address 4 ∧
      Cached P a b out (Nat.clog 2 P) (NLAFixedArityToom.paddedCount 2 P) f ∧
      P ≤ NLAFixedArityToom.paddedCount 2 P ∧
      NLAFixedArityToom.paddedCount 2 P<2*P ∧ Effect P out s f ∧
      ticks ≤ 3*Nat.clog 2 P+27 := by
 let u:=prepared 0 1 setupAssignments s
 have hstart : s.pc=address 0 := by simpa only [address,List.take_zero,List.sum_nil] using hpc
 have heu:=setup_execution 0 1 setupAssignments (by decide) rfl s hstart
 have hready:=setup_ready P a b out {s with pc:=0} hP ha hb ho
 have hcu : Core P a b out u :=
  core_transfer P a b out _ u hready.1 (by intros;rfl)
 have hu1004 : u.indices 1004=P := hready.2
 have heuEff : Effect P out s u := prepared_effect P out 0 1 setupAssignments
  (by simp [setupAssignments,destination]) s
 let v : MachineState:={u with pc:=address 2}
 have hev : execute wrapperProgram 1 u=some v := by
  have he:=branch_execution 1 76000 76091 (address 12) (address 2) (by decide) rfl u rfl
  have hn : ¬u.indices 76000<u.indices 76091 := by rw [hcu.count_eq,hcu.one_eq];omega
  simpa only [hn,if_false] using he
 obtain ⟨w,hew,hwp,h64,h65,hcover,hupper,hmem,hreg,hindex⟩:=
  capacity_call P v rfl hu1004
 rw [h64] at hcover hupper
 have hcw : Core P a b out w :=
  core_transfer P a b out v w (core_pc P a b out _ u hcu) hindex
 let f:=prepared 3 4 layoutAssignments w
 have hef:=setup_execution 3 4 layoutAssignments (by decide) rfl w hwp
 have hcraw:=layout_ready P a b out (Nat.clog 2 P) (NLAFixedArityToom.paddedCount 2 P)
  {w with pc:=0} (core_pc P a b out 0 w hcw) h64 h65
 have hcf : Cached P a b out (Nat.clog 2 P) (NLAFixedArityToom.paddedCount 2 P) f :=
  cached_transfer P a b out _ _ _ f hcraw (by intros;rfl)
 have hEf : Effect P out s f :=
  effect_trans P out s w f
   (effect_trans P out s v w (effect_pc P out _ s u heuEff)
    (capacity_effect P out v w hmem hreg hindex))
   (prepared_effect P out 3 4 layoutAssignments (by simp [layoutAssignments,destination]) w)
 refine ⟨13+1+(3*Nat.clog 2 P+6)+7,f,?_,rfl,hcf,hcover,?_,hEf,by omega⟩
 · rw [show 13+1+(3*Nat.clog 2 P+6)+7=(setupAssignments.length+1)+(1+((3*Nat.clog 2 P+6)+(layoutAssignments.length+1))) by simp only [setupAssignments,layoutAssignments,List.length_cons,List.length_nil];omega]
   rw [execute_add,heu,Option.bind_some,execute_add,hev,Option.bind_some,
    execute_add,hew,Option.bind_some,hef]
 · simpa only [max_eq_right (by omega : 1≤P)] using hupper

theorem pad_phase (entry callEntry next input output P a b out h N source target : ℕ)
    (he : entry<14) (hcall : callEntry<14)
    (hb : block entry=call entry callEntry (program (padAssignments input output)))
    (hbCall : block callEntry=call callEntry next NLAPolynomialPadCopy.padCopyProgram)
    (p : Polynomial ℂ) (s : MachineState) (hpc : s.pc=address entry)
    (hc : Cached P a b out h N s) (hPN : P≤N)
    (hinput : 76000 ≤ input) (houtput : 76000 ≤ output)
    (hs : s.indices input=source) (ht : s.indices output=target)
    (hsep : target+2*N≤source ∨ source+2*P≤target)
    (hfirst : out≤target) (hlast : target+2*N≤workspaceEnd P out)
    (hp : p.degree<(P:WithBot ℕ))
    (hwords : ∀i,i<P → readComplex s.memory source i=p.coeff i) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address next ∧
      Cached P a b out h N f ∧ (∀i,i<N → readComplex f.memory target i=p.coeff i) ∧
      (∀x,x<target ∨ target+2*N≤x → f.memory x=s.memory x) ∧
      Effect P out s f ∧ ticks≤19*N+33 := by
 let u:=prepared entry callEntry (padAssignments input output) s
 have heu:=setup_execution entry callEntry (padAssignments input output) he hb s hpc
 have hcu:=cached_prepared P a b out h N entry callEntry (padAssignments input output)
  (Or.inl ⟨input,output,rfl⟩) s hc
 have hready:=pad_ready P a b out h N input output source target {s with pc:=0}
  (cached_pc P a b out h N 0 s hc) hinput houtput hs ht
 obtain ⟨ticks,f,hef,hfp,hr,hclock⟩:=
  pad_call callEntry next N P source target hcall hbCall p u rfl hPN hsep
   hready.1 hready.2.1 hready.2.2.1 hready.2.2.2
   (by intro i hi;rw [prepared_memory];exact hwords i hi)
 have hcf:=cached_transfer P a b out h N u f hcu (by
  intro i hi
  exact hr.indices i (by omega))
 have hEf : Effect P out s f :=
  effect_trans P out s u f
   (prepared_effect P out entry callEntry (padAssignments input output)
    (by simp [padAssignments,destination]) s)
   (pad_effect P N source target out p u f hfirst hlast hr)
 refine ⟨5+ticks,f,?_,hfp,hcf,?_,?_,hEf,by omega⟩
 · change execute wrapperProgram ((padAssignments input output).length+1+ticks) s=some f
   rw [execute_add,heu,Option.bind_some,hef]
 · intro i hi
   simpa only [NLANewtonReciprocal.truncate_eq_self P p hp] using hr.coefficients i hi
 · intro x hx
   exact (hr.memory x hx).trans (congrFun (prepared_memory entry callEntry _ s) x)

end NLAQuotientProductWrapperPadding
