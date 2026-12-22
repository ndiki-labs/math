module
import all C12DenseCliqueAttachment
import all C12CliqueEar

/-! Christian Hissibini, private. For any clique, the paths on
three and five exterior vertices used by the cut argument are actual
ears with the prescribed distinct clique labels. -/
namespace Erdos556External.C12CliqueExteriorPaths

open RamseyC12 C12CliqueEar
set_option autoImplicit false

def attachments {n r : Nat} (G : Graph n) (f : Fin r→Fin n) (x : Fin n) : Finset (Fin r) :=
  Finset.univ.filter (fun i=>G.adj x (f i)=true)

theorem attached {n r : Nat} {G : Graph n} {f : Fin r→Fin n} {x : Fin n} {a : Fin r}
    (h : a∈attachments G f x) : G.adj x (f a)=true := (Finset.mem_filter.mp h).2

theorem distinct_labels {n r : Nat} {G : Graph n} {f : Fin r→Fin n} {x z : Fin n}
    (double : 2≤(attachments G f x).card) (other : 0<(attachments G f z).card) :
    ∃ a b : Fin r,a≠b ∧ G.adj x (f a)=true ∧ G.adj z (f b)=true := by
  obtain ⟨b,hb⟩ := Finset.card_pos.mp other
  have less : ({b}:Finset (Fin r)).card<(attachments G f x).card := by simp;omega
  obtain ⟨a,ha,no⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  exact ⟨a,b,by simpa only [Finset.mem_singleton] using no,attached ha,attached hb⟩

theorem ear_three {n r : Nat} (G : Graph n) (f : Fin r→Fin n)
    {x y z : Fin n} (offX : ∀ i,x≠f i) (offY : ∀ i,y≠f i) (offZ : ∀ i,z≠f i)
    (different : x≠z) (xy : G.adj x y=true) (yz : G.adj y z=true)
    {a b : Fin r} (labels : a≠b) (xa : G.adj x (f a)=true) (zb : G.adj z (f b)=true) :
    Nonempty (Ear G f 3 (by decide)) := by
  have xY : x≠y := by rintro rfl; simp [G.loopless] at xy
  have yZ : y≠z := by rintro rfl; simp [G.loopless] at yz
  let v : Fin 3→Fin n := ![x,y,z]
  refine ⟨⟨a,b,labels,v,?_,?_,(G.symm _ _).trans xa,?_,zb⟩⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro i
    fin_cases i
    · exact offX
    · exact offY
    exact offZ
  intro i j step
  have jValue := j.isLt
  fin_cases i
  · have eq : j=1 := Fin.ext (by exact step)
    subst j
    exact xy
  · have eq : j=2 := Fin.ext (by exact step)
    subst j
    exact yz
  change j.val=3 at step
  omega

theorem ear_five {n r : Nat} (G : Graph n) (f : Fin r→Fin n)
    (v : Fin 5→Fin n) (distinct : Function.Injective v) (off : ∀ i j,v i≠f j)
    (link : ∀ i j : Fin 5,j.val=i.val+1 → G.adj (v i) (v j)=true)
    {a b : Fin r} (labels : a≠b) (xa : G.adj (v 0) (f a)=true) (zb : G.adj (v 4) (f b)=true) :
    Nonempty (Ear G f 5 (by decide)) :=
  ⟨⟨a,b,labels,v,distinct,off,(G.symm _ _).trans xa,link,zb⟩⟩

#print axioms ear_three
#print axioms ear_five

end Erdos556External.C12CliqueExteriorPaths
