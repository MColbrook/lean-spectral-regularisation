module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateDriverWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateDriver
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector
  NLARootSeedPhysicalGramMath NLARootSeedGramSchmidt
  NLARootAssemblyCoordinateRound NLARootAssemblyCoordinateOuter NLARootAssemblyCoordinateInvariant
open scoped Classical

structure Done (n source output reference residual frontier p : ℕ)
    (F f : Fin n → E n) (c : Fin n → ℂ) (o : MachineState) : Prop
    extends Parameters n source output reference residual frontier o where
  counter : o.indices 92010=n
  independent : LinearIndependent ℂ f
  scalars : ∀ i,c i≠0
  source_columns : ∀ i : Fin n,matrixColumn n source o.memory i=f i
  output_columns : ∀ i : Fin n,outputColumn n output o.memory i=scaledGram f c i
  original : ∀ i : Fin n, i.val < p → f i=F i
  standard : ∀ i : Fin n, p ≤ i.val → ∃ k : Fin n,f i=coord k

theorem run_from (n source output reference residual frontier p b r : ℕ)
    (F f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState)
    (cur : Current n source output reference residual frontier p b r F f c s) :
    ∃ t o g d,execute loop t s=some o ∧ Halted loop o ∧ t≤(n-r)*charge n+2 ∧
      Done n source output reference residual frontier p F g d o ∧ Frame source frontier s o := by
  by_cases close : n≤r ∨ n≤b
  · have cond : s.indices 92000≤s.indices 150000 ∨ s.indices 92000≤s.indices 92010 := by
      rwa [cur.count,cur.coordinate,cur.counter]
    obtain ⟨u,hu,run,hh⟩:=stop s cur.pc cond
    obtain ⟨full,li⟩:=finish F f cur.good close
    refine ⟨_,_,f,c,run,hh,by omega,?_,⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩⟩
    refine ⟨cur.toParameters.pc_transfer _,cur.counter.trans full,li,cur.scalars,cur.source_columns,?_,
      cur.good.original,?_⟩
    · intro i;exact cur.previous i (full ▸ i.isLt)
    · intro i hi;exact cur.good.standard i hi (full ▸ i.isLt)
  · have hb : b<n := by omega
    have hr : r<n := by omega
    obtain ⟨u,m,b',c',em,uc,next,fm⟩:=step n source output reference residual frontier p b r F f c s cur hb hr
    obtain ⟨v,o,g,d,eo,hh,vc,done',fo⟩:=run_from n source output reference residual frontier p b' (r+1)
      F (candidate f ⟨b,hb⟩ ⟨r,hr⟩) c' m next
    have run:=NLAScalarTrialSelector.execute_trans loop u v s m o em eo
    have clockStep : (n-r)*charge n=(n-(r+1))*charge n+charge n := by
      rw [show n-r=n-(r+1)+1 by omega,Nat.succ_mul]
    refine ⟨_,_,g,d,run,hh,by omega,done',?_⟩
    exact ⟨fun a ha=>(fo.memory a ha).trans (fm.memory a ha),
      fun i hi=>(fo.indices i hi).trans (fm.indices i hi),fun i hi=>(fo.reals i hi).trans (fm.reals i hi)⟩
termination_by n-r

/-- Starting from an independent retained prefix and its physical Gram--Schmidt columns,
a fixed ordinary program constructs a complete basis, appending only standard coordinates.
The bound counts every instruction through halting, including rejected trials. -/
theorem complete (n source output reference residual frontier p : ℕ)
    (f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState)
    (hp : p≤n) (ind : LinearIndepOn ℂ f (ids n p))
    (params : Parameters n source output reference residual frontier s)
    (pc : s.pc=0) (co : s.indices 92010=p) (start : s.indices 150000=0)
    (sc : ∀ i,c i≠0) (src : ∀ i : Fin n,matrixColumn n source s.memory i=f i)
    (out : ∀ i : Fin n,i.val<p → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t o g d,execute loop t s=some o ∧ Halted loop o ∧ t≤473*(n+1)^3 ∧
      Done n source output reference residual frontier p f g d o ∧ Frame source frontier s o := by
  obtain ⟨t,o,g,d,ex,hh,cost,done',frame⟩:=run_from n source output reference residual frontier p p 0 f f c s
    ⟨params,pc,co,start,sc,src,out,good_start f hp ind⟩
  refine ⟨t,o,g,d,ex,hh,?_,done',frame⟩
  simp only [Nat.sub_zero,charge] at cost
  nlinarith only [cost,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]

end NLARootAssemblyCoordinateDriver
end
