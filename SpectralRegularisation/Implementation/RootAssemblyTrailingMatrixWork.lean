module


public import SpectralRegularisation.Implementation.RootAssemblyTrailingWriteWork
public import SpectralRegularisation.Implementation.RootAssemblyTrailingAddressWork
public import SpectralRegularisation.Implementation.RootAssemblyGridShiftedBlockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement NLARootAssemblyPhysicalChild
open NLARootAssemblyGridOrigin

theorem read_re (n base:ℕ) (mem:ℕ→ℝ) (i j:Fin n) :
    (readMatrix mem base n i j).re=mem (base+word n i j 0):=by simp [readMatrix,NLAMatrixBlockGather.complexWord,word]
theorem read_im (n base:ℕ) (mem:ℕ→ℝ) (i j:Fin n) :
    (readMatrix mem base n i j).im=mem (base+word n i j 1):=by simp [readMatrix,NLAMatrixBlockGather.complexWord,word,Nat.add_assoc]

/-- Matrix meaning of the in-place lower-right update. The original source
for the added matrix is the perturbation at the head of the returned child packet. -/
theorem write_matrix (s:MachineState) (n m:ℕ) (hm:m≤n) (nn:s.indices 150082=n)
    (dn:s.indices 114013=n-m)
    (sep:startWord n (n-m) (s.indices 91065)+2*n*(n-m)≤s.indices 150100) :
    let d:=n-m
    let T:=readMatrix s.memory (s.indices 91065) n
    let U:=readMatrix s.memory (s.indices 150100) d
    let z:ℂ:=⟨s.registers 8,s.registers 13⟩
    ∃ t f,execute writeTrailing t {s with pc:=0}=some f ∧ Halted writeTrailing f ∧
      t≤18*d*d+15*d+35 ∧
      let F:=readMatrix f.memory (s.indices 91065) n
      (∀ a b:Fin n,a.val<m ∨ b.val<m → F a b=T a b) ∧
      F.submatrix (trailing n m) (trailing n m)=T.submatrix (trailing n m) (trailing n m)+(2:ℂ) • U+z • 1 := by
  intro d T U z
  obtain ⟨t,f,ex,hf,ct,hit,frame⟩:=write_trailing s n d nn dn (Nat.sub_le n m) sep
  refine ⟨t,f,ex,hf,ct,?_⟩
  intro F
  have size:m+d=n:=by dsimp [d];omega
  let base:=s.indices 91065
  let a:=startWord n d base
  have low (r c:Fin d) (b:ℕ) :
      base+word n (trailing n m r) (trailing n m c) b=a+word n r c b:=
    lower_addr size base r c b
  constructor
  · intro r c outside
    apply Complex.ext
    · change (readMatrix f.memory base n r c).re=(readMatrix s.memory base n r c).re
      rw [read_re,read_re]
      exact frame _ (upper_frame size base c.isLt (by decide : 0<2) outside)
    · change (readMatrix f.memory base n r c).im=(readMatrix s.memory base n r c).im
      rw [read_im,read_im]
      exact frame _ (upper_frame size base c.isLt (by decide : 1<2) outside)
  · ext r c
    change readMatrix f.memory base n (trailing n m r) (trailing n m c)=
      readMatrix s.memory base n (trailing n m r) (trailing n m c)+
        (2:ℂ)*readMatrix s.memory (s.indices 150100) d r c+z*(1:CMatrix d) r c
    have re:=hit r r.isLt c c.isLt 0 (by decide)
    have im:=hit r r.isLt c c.isLt 1 (by decide)
    have twoR:(2:ℂ).re=2:=by norm_num
    have twoI:(2:ℂ).im=0:=by norm_num
    by_cases same:r=c
    · subst c
      apply Complex.ext
      · simp only [Matrix.one_apply_eq,mul_one,Complex.add_re,Complex.mul_re,twoR,twoI,zero_mul,sub_zero,read_re,low]
        simpa [a,base,z] using re
      · simp only [Matrix.one_apply_eq,mul_one,Complex.add_im,Complex.mul_im,twoR,twoI,zero_mul,add_zero,read_im,low]
        simpa [a,base,z] using im
    · have nv:r.val≠c.val:=fun h=>same (Fin.ext h)
      apply Complex.ext
      · simp only [Matrix.one_apply_ne same,mul_zero,add_zero,Complex.add_re,Complex.mul_re,twoR,twoI,zero_mul,sub_zero,read_re,low]
        simpa [a,base,z,nv] using re
      · simp only [Matrix.one_apply_ne same,mul_zero,add_zero,Complex.add_im,Complex.mul_im,twoR,twoI,zero_mul,add_zero,read_im,low]
        simpa [a,base,z,nv] using im

end NLARootAssemblyShiftWrite
end
