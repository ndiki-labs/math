module
public meta import Lean.PrivateName
import all C13CliqueSixBandCertificates
import all C13CliqueSixPathContacts

/-! Christian Hissibini, private. Count excess path contacts without
enumerating graphs: a small collection of certified words bounds each row family. -/
namespace Erdos556External.C13CliqueSixOffContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSixOffRows
open C13CliqueSixBandPaths C13CliqueSixBandCertificates
open C13CliqueSixPathContacts (ends)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

macro "bandSixOnce%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixBandPaths
    `Erdos556External.C13CliqueSixBandPaths.band_once))

noncomputable def row (M : Shortest G f 6) (z : Fin n) : Finset (Fin 8) :=
  Finset.univ.filter (fun i=>bandIndex M.length i∈slots M z)

private theorem parent_image (p : Nat) (g : Fin 4) :
    (parent g).image (bandIndex p)=masks p g := by
  fin_cases g <;> simp [parent,masks,bandIndex]

private theorem exact_shape (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n} {g : Fin 4}
    (sub : slots M z⊆masks M.length g) :
    row M z⊆parent g ∧ (row M z).card=(slots M z).card := by
  have one : Function.Injective (bandIndex M.length) := fun _ _ eq=>
    (bandSixOnce%) M long (Fin.ext eq)
  have within : row M z⊆parent g := by
    intro i hi
    have yes := sub (Finset.mem_filter.mp hi).2
    rw [←parent_image] at yes
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp yes
    exact (one eq) ▸ hp
  have all : (row M z).image (bandIndex M.length)=slots M z := by
    ext v
    constructor
    · rintro t
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp t
      exact (Finset.mem_filter.mp hi).2
    intro hv
    have inMask := sub hv
    rw [←parent_image] at inMask
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp inMask
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hv⟩,eq⟩
  exact ⟨within,(Finset.card_image_of_injective _ one).symm.trans (congrArg Finset.card all)⟩

private theorem use_word (M : Shortest G f 6) (long : 11≤M.length)
    {t : Nat} [NeZero t] (w : Fin t ↪ Fin n) (out : ∀ i,w i∉Set.range f)
    (off : ∀ i,w i∉Set.range M.route.path.vertex)
    (profile : Fin t→Finset (Fin 8)) (covered : ∀ i,profile i⊆row M (w i))
    (L : List Nat) (check : certificate profile L) : False := by
  obtain ⟨low,high,once,start,finish,edges⟩ := check
  have edge_contact (i : Fin t) (j : Fin 8) (hit : decide (j∈profile i)=true) :
      bandIndex M.length j∈slots M (w i) := (Finset.mem_filter.mp (covered i (of_decide_eq_true hit))).2
  exact excludes M long w out off (fun i j=>decide (j∈profile i)) (fun _ _=>false)
    edge_contact (by simp) low (by omega) (word L) once edges M.route.a M.route.b M.route.distinct
    (by rw [start,first_band];exact M.route.first) (by rw [finish,last_band];exact M.route.last)

private noncomputable def grouped (M : Shortest G f 6) (U : Finset (Fin n)) (g : Fin 4) : Finset (Fin n) :=
  U.filter (fun x=>4≤(row M x).card ∧ row M x⊆parent g)

private theorem capped (M : Shortest G f 6) (long : 11≤M.length) (U : Finset (Fin n))
    (out : ∀ x∈U,x∉Set.range f) (off : ∀ x∈U,x∉Set.range M.route.path.vertex)
    (g : Fin 4) : (grouped M U g).card≤2 := by
  classical
  let S := grouped M U g
  by_contra! many
  change 2<S.card at many
  obtain ⟨V,sub,shape⟩ := Finset.exists_subset_card_eq (show 3≤S.card by omega)
  let e := (finCongr shape.symm).trans V.equivFin.symm
  let w : Fin 3 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
  have found (i : Fin 3) : w i∈S := sub (e i).property
  have ready (i : Fin 3) : w i∈U := (Finset.mem_filter.mp (found i)).1
  have each (i : Fin 3) : ∃ j : Fin (arity g),dictionary g j=row M (w i) := by
    obtain ⟨_,large,cover⟩ := Finset.mem_filter.mp (found i)
    exact find_code cover large
  let a (i : Fin 3) := Classical.choose (each i)
  let mask : Fin 3→Finset (Fin 8) := ![dictionary g (a 0),dictionary g (a 1),dictionary g (a 2)]
  have cover (i : Fin 3) : mask i⊆row M (w i) := by
    have eq (j : Fin 3) : dictionary g (a j)=row M (w j) := Classical.choose_spec (each j)
    fin_cases i
    · exact (eq 0).le
    · exact (eq 1).le
    exact (eq 2).le
  exact use_word M long w (fun i=>out _ (ready i)) (fun i=>off _ (ready i))
    mask cover (triple g (a 0) (a 1) (a 2)) (triple_checked g (a 0) (a 1) (a 2))

private theorem five_profile (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex) (big : 5≤(slots M z).card) :
    ∃ i : Fin 2,broad i=row M z := by
  obtain ⟨g,shape⟩ := shape M long out off (by omega)
  have ⟨within,count⟩ := exact_shape M long shape
  have enough : 5≤(row M z).card := by omega
  have h := Finset.card_le_card within
  fin_cases g
  · have : (parent 0).card=4 := by decide +kernel
    change (row M z).card≤(parent 0).card at h
    omega
  · have : (parent 1).card=4 := by decide +kernel
    change (row M z).card≤(parent 1).card at h
    omega
  · exact ⟨0,(Finset.eq_of_subset_of_card_le within (show (parent 2).card≤(row M z).card from
      (show (parent 2).card=5 by decide +kernel) ▸ enough)).symm⟩
  exact ⟨1,(Finset.eq_of_subset_of_card_le within (show (parent 3).card≤(row M z).card from
    (show (parent 3).card=5 by decide +kernel) ▸ enough)).symm⟩

private theorem five_cap (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    (W.filter (fun x=>5≤(slots M x).card)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨wx,bx⟩ := Finset.mem_filter.mp hx
  obtain ⟨wy,byy⟩ := Finset.mem_filter.mp hy
  obtain ⟨a,first⟩ := five_profile M long (out x wx) (off x wx) bx
  obtain ⟨b,last⟩ := five_profile M long (out y wy) (off y wy) byy
  have apart : x≠y := ne
  let w : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp [apart,apart.symm] at same ⊢⟩
  have cover (i : Fin 2) : (![broad a,broad b] : Fin 2→Finset (Fin 8)) i⊆row M (w i) := by
    fin_cases i
    · exact first.le
    exact last.le
  exact use_word M long w (by intro i;fin_cases i;exact out x wx;exact out y wy)
    (by intro i;fin_cases i;exact off x wx;exact off y wy) _ cover (twin a b) (twin_checked a b)

private theorem drop_right : ∀ g : Fin 4,
    ((parent g).filter (fun i=>i≠4 ∧ i≠5))⊆parent 0 ∨
    ((parent g).filter (fun i=>i≠4 ∧ i≠5))⊆parent 2 := by decide +kernel

private theorem drop_left : ∀ g : Fin 4,
    ((parent g).filter (fun i=>i≠2 ∧ i≠3))⊆parent 1 ∨
    ((parent g).filter (fun i=>i≠2 ∧ i≠3))⊆parent 3 := by decide +kernel

private theorem drop_both : ∀ g : Fin 4,
    ((parent g).filter (fun i=>i≠2 ∧ i≠3 ∧ i≠4 ∧ i≠5))⊆parent 2 := by decide +kernel

def bonus (u j : Nat) : Nat := min (u+1) (if j=2 then 3 else if j=1 then 5 else 9)

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))≤
      4*W.card+bonus W.card (ends M) := by
  classical
  let U := W.filter (fun x=>0<(attachments G f x).card)
  let A := U.filter (fun x=>4≤(slots M x).card)
  let B := W.filter (fun x=>5≤(slots M x).card)
  have live (x : Fin n) (hx : x∈U) : 0<(attachments G f x).card := (Finset.mem_filter.mp hx).2
  have outU (x : Fin n) (hx : x∈U) := out x (Finset.mem_of_mem_filter x hx)
  have offU (x : Fin n) (hx : x∈U) := off x (Finset.mem_of_mem_filter x hx)
  have sizeB : B.card≤1 := five_cap M long W out off
  have sizeA : A.card≤W.card := Finset.card_le_card
    ((Finset.filter_subset (fun x=>4≤(slots M x).card) U).trans (Finset.filter_subset _ _))
  have all (x : Fin n) (hx : x∈A) : ∃ g : Fin 4,x∈grouped M U g := by
    obtain ⟨xU,big⟩ := Finset.mem_filter.mp hx
    obtain ⟨g,shape⟩ := shape M long (outU x xU) (offU x xU) big
    obtain ⟨coverage,count⟩ := exact_shape M long shape
    exact ⟨g,Finset.mem_filter.mpr ⟨xU,by omega,coverage⟩⟩
  have rightProhibited (h : 2≤(attachments G f M.route.x).card) {x : Fin n} (hx : x∈U) :
      (4 : Fin 8)∉row M x ∧ (5 : Fin 8)∉row M x := by
    constructor <;> intro yes
    · exact missing_right M long (outU x hx) (offU x hx) (live x hx) h (v := M.length-3) (by omega) (by omega)
        (Finset.mem_filter.mp yes).2
    exact missing_right M long (outU x hx) (offU x hx) (live x hx) h (v := M.length-2) (by omega) (by omega)
      (Finset.mem_filter.mp yes).2
  have leftProhibited (h : 2≤(attachments G f M.route.y).card) {x : Fin n} (hx : x∈U) :
      (2 : Fin 8)∉row M x ∧ (3 : Fin 8)∉row M x := by
    constructor <;> intro yes
    · exact missing_left M long (outU x hx) (offU x hx) (live x hx) h (v := 2) (by decide) (by decide)
        (Finset.mem_filter.mp yes).2
    exact missing_left M long (outU x hx) (offU x hx) (live x hx) h (v := 3) (by decide) (by decide)
      (Finset.mem_filter.mp yes).2
  have capG (i : Fin 4) : (grouped M U i).card≤2 := capped M long U outU offU i
  have leftMark (h : 2≤(attachments G f M.route.x).card) : A.card≤4 := by
    have sub : A⊆grouped M U 0∪grouped M U 2 := by
      intro x hx
      obtain ⟨g,hg⟩ := all x hx
      obtain ⟨xU,big,part⟩ := Finset.mem_filter.mp hg
      obtain ⟨w,z⟩ := rightProhibited h xU
      have included : row M x⊆(parent g).filter (fun i=>i≠4 ∧ i≠5) :=
        fun i hi=>Finset.mem_filter.mpr ⟨part hi,fun eq=>w (eq ▸ hi),fun eq=>z (eq ▸ hi)⟩
      rcases drop_right g with h₀|h₂
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xU,big,included.trans h₀⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,big,included.trans h₂⟩)
    have pay := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := capG 0
    have := capG 2
    omega
  have rightMark (h : 2≤(attachments G f M.route.y).card) : A.card≤4 := by
    have sub : A⊆grouped M U 1∪grouped M U 3 := by
      intro x hx
      obtain ⟨g,hg⟩ := all x hx
      obtain ⟨xU,big,part⟩ := Finset.mem_filter.mp hg
      obtain ⟨w,z⟩ := leftProhibited h xU
      have included : row M x⊆(parent g).filter (fun i=>i≠2 ∧ i≠3) :=
        fun i hi=>Finset.mem_filter.mpr ⟨part hi,fun eq=>w (eq ▸ hi),fun eq=>z (eq ▸ hi)⟩
      rcases drop_left g with h₁|h₃
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xU,big,included.trans h₁⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,big,included.trans h₃⟩)
    have pay := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := capG 1
    have := capG 3
    omega
  have bothMark (h₀ : 2≤(attachments G f M.route.x).card)
      (h₁ : 2≤(attachments G f M.route.y).card) : A.card≤2 := by
    have sub : A⊆grouped M U 2 := by
      intro x hx
      obtain ⟨g,hg⟩ := all x hx
      obtain ⟨xU,big,part⟩ := Finset.mem_filter.mp hg
      obtain ⟨t₀,t₁⟩ := leftProhibited h₁ xU
      obtain ⟨b₀,b₁⟩ := rightProhibited h₀ xU
      have included : row M x⊆(parent g).filter (fun i=>i≠2 ∧ i≠3 ∧ i≠4 ∧ i≠5) :=
        fun i hi=>Finset.mem_filter.mpr
          ⟨part hi,fun eq=>t₀ (eq ▸ hi),fun eq=>t₁ (eq ▸ hi),fun eq=>b₀ (eq ▸ hi),fun eq=>b₁ (eq ▸ hi)⟩
      exact Finset.mem_filter.mpr ⟨xU,big,included.trans (drop_both g)⟩
    exact (Finset.card_le_card sub).trans (capG 2)
  have universal : A.card≤8 := by
    let S (i : Fin 4) := grouped M U i
    have sub : A⊆((S 0∪S 1)∪S 2)∪S 3 := by
      intro x hx
      obtain ⟨g,hg⟩ := all x hx
      fin_cases g
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
      exact Finset.mem_union_right _ hg
    have overall := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have one := Finset.card_union_le (S 0∪S 1) (S 2)
    have two := Finset.card_union_le (S 0) (S 1)
    have row (i : Fin 4) : (S i).card≤2 := capG i
    have := row 0
    have := row 1
    have := row 2
    have := row 3
    omega
  have combined : A.card+B.card≤bonus W.card (ends M) := by
    unfold bonus
    apply le_min (by omega)
    unfold ends
    by_cases a : 2≤(attachments G f M.route.x).card <;>
      by_cases b : 2≤(attachments G f M.route.y).card <;> simp [a,b]
    · have := bothMark a b
      omega
    · have := leftMark a
      omega
    · have := rightMark b
      omega
    omega
  have point (x : Fin n) (hx : x∈W) :
      (slots M x).card+(if 0<(attachments G f x).card then 1 else 0) ≤
        4+(if x∈A then 1 else 0)+(if x∈B then 1 else 0) := by
    have cap := at_most_five M long (out x hx) (off x hx)
    have a : x∈A ↔ 0<(attachments G f x).card ∧ 4≤(slots M x).card := by
      simp only [A,U,Finset.mem_filter,hx,true_and]
    have b : x∈B ↔ 5≤(slots M x).card := by simp [B,hx]
    rw [ite_congr (propext a) (fun _=>rfl) (fun _=>rfl),ite_congr (propext b) (fun _=>rfl) (fun _=>rfl)]
    split <;> split <;> split <;> omega
  have pay := Finset.sum_le_sum (s:=W) point
  have pick (S : Finset (Fin n)) (sub : S⊆W) : W.filter (fun x=>x∈S)=S := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at pay
  rw [pick A ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
    pick B (Finset.filter_subset _ _),Nat.mul_comm W.card 4] at pay
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  omega

#print axioms paid
end Erdos556External.C13CliqueSixOffContacts
