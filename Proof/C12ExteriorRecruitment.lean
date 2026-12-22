module
import all C12ExteriorGeodesic

/-! Christian Hissibini, private. Recruit a pair of different exterior
vertices with distinct attachment labels, one outside the reserved
pair. Each missing option would disconnect an indicated actual deletion. -/
namespace Erdos556External.C12ExteriorRecruitment

open SimpleGraph C12ExteriorGeodesic
set_option autoImplicit false
universe u v

private theorem stays {V : Type u} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) {good : V→Prop}
    (closed : ∀ a b,good a → G.Adj a b → good b) (start : good x) : good y := by
  induction p with
  | nil => exact start
  | cons edge rest ih => exact ih (closed _ _ start edge)

theorem recruit_labels_from_attachment {V : Type u} {K : Type v} (G : SimpleGraph V)
    (label : K→V) (once : Function.Injective label)
    (I S : Set V) (reserved : Set K) (labelClean : ∀ a,label a∉I)
    (insideClean : ∀ x∈S,x∉I ∧ x∉Set.range label)
    (exteriorBlock : ∀ x∈S,∀ y,y∉S → y∉I → y∉Set.range label → ¬G.Adj x y)
    (two : ∃ u∈S,∃ v∈S,u≠v) (twoLabels : ∀ a : K,∃ b,b≠a)
    (first : ∃ x∈S,∃ a,a∉reserved ∧ G.Adj x (label a))
    (afterOne : ∀ v : V,(G.induce (I∪{v})ᶜ).Connected) :
    ∃ x∈S,∃ y∈S,LabelPair (fun u a=>G.Adj u (label a)) (·∉reserved) x y := by
  classical
  obtain ⟨u,hu,v,hv,uv⟩ := two
  have any_label (x : V) (hx : x∈S) (y : V) (hy : y∉S) (outsideI : y∉I)
      (edge : G.Adj x y) : y∈Set.range label := by
    by_contra noLabel
    exact exteriorBlock x hx y hy outsideI noLabel edge
  obtain ⟨x,hx,a,ha,xa⟩ := first
  have another_vertex : ∃ y∈S,y≠x ∧ ∃ b,G.Adj y (label b) := by
    by_contra! missing
    obtain ⟨z,hz,zx⟩ : ∃ z∈S,z≠x := by
      by_cases equal : u=x
      · exact ⟨v,hv,fun eq=>uv (equal.trans eq.symm)⟩
      exact ⟨u,hu,equal⟩
    let start : ↥((I∪{x})ᶜ) := ⟨z,by
      rintro (old | equal)
      · exact (insideClean z hz).1 old
      exact zx equal⟩
    let finish : ↥((I∪{x})ᶜ) := ⟨label a,by
      rintro (old | equal)
      · exact labelClean a old
      exact (insideClean x hx).2 ⟨a,equal⟩⟩
    obtain ⟨p⟩ := afterOne x start finish
    have still : finish.val∈S := stays p (good := fun z=>z.val∈S) (by
      intro u v hu edge
      by_contra outside
      obtain ⟨b,eq⟩ := any_label u.val hu v.val outside (fun yes=>v.property (Or.inl yes)) edge
      have notX : u.val≠x := fun equal=>u.property (Or.inr equal)
      exact missing u.val hu notX b (by rw [eq];exact edge)) hz
    exact (insideClean (label a) still).2 ⟨a,rfl⟩
  have another_label : ∃ z∈S,∃ b,b≠a ∧ G.Adj z (label b) := by
    by_contra! missing
    obtain ⟨b,ba⟩ := twoLabels a
    let start : ↥((I∪{label a})ᶜ) := ⟨x,by
      rintro (old | equal)
      · exact (insideClean x hx).1 old
      exact (insideClean x hx).2 ⟨a,equal.symm⟩⟩
    let finish : ↥((I∪{label a})ᶜ) := ⟨label b,by
      rintro (old | equal)
      · exact labelClean b old
      exact ba (once equal)⟩
    obtain ⟨p⟩ := afterOne (label a) start finish
    have still : finish.val∈S := stays p (good := fun z=>z.val∈S) (by
      intro u v hu edge
      by_contra outside
      obtain ⟨c,eq⟩ := any_label u.val hu v.val outside (fun yes=>v.property (Or.inl yes)) edge
      have notA : c≠a := fun equal=>v.property (Or.inr (by rw [←eq,equal];exact Set.mem_singleton _) )
      exact missing u.val hu c notA (by rw [eq];exact edge)) hx
    exact (insideClean (label b) still).2 ⟨b,rfl⟩
  obtain ⟨y,hy,yx,b,yb⟩ := another_vertex
  by_cases distinct : a≠b
  · exact ⟨x,hx,y,hy,yx.symm,a,b,ha,xa,yb,distinct⟩
  have equal : a=b := Classical.byContradiction distinct
  obtain ⟨z,hz,c,ca,zc⟩ := another_label
  by_cases zx : z=x
  · have yA : G.Adj y (label a) := equal ▸ yb
    have xC : G.Adj x (label c) := zx ▸ zc
    exact ⟨y,hy,x,hx,yx,a,c,ha,yA,xC,ca.symm⟩
  exact ⟨x,hx,z,hz,(fun eq=>zx eq.symm),a,c,ha,xa,zc,ca.symm⟩

theorem recruit_labels {V : Type u} {K : Type v} (G : SimpleGraph V)
    (label : K→V) (once : Function.Injective label)
    (I S : Set V) (reserved : Set K) (labelClean : ∀ a,label a∉I)
    (insideClean : ∀ x∈S,x∉I ∧ x∉Set.range label)
    (exteriorBlock : ∀ x∈S,∀ y,y∉S → y∉I → y∉Set.range label → ¬G.Adj x y)
    (two : ∃ u∈S,∃ v∈S,u≠v) (twoLabels : ∀ a : K,∃ b,b≠a)
    (available : ∃ a,a∉reserved)
    (afterReserved : (G.induce (I∪label '' reserved)ᶜ).Connected)
    (afterOne : ∀ v : V,(G.induce (I∪{v})ᶜ).Connected) :
    ∃ x∈S,∃ y∈S,LabelPair (fun u a=>G.Adj u (label a)) (·∉reserved) x y := by
  classical
  obtain ⟨u,hu,v,hv,uv⟩ := two
  obtain ⟨q,qAvailable⟩ := available
  have any_label (x : V) (hx : x∈S) (y : V) (hy : y∉S) (outsideI : y∉I)
      (edge : G.Adj x y) : y∈Set.range label := by
    by_contra noLabel
    exact exteriorBlock x hx y hy outsideI noLabel edge
  have first : ∃ x∈S,∃ a,a∉reserved ∧ G.Adj x (label a) := by
    by_contra! missing
    let x : ↥((I∪label '' reserved)ᶜ) := ⟨u,by
      rintro (inside | ⟨a,_,eq⟩)
      · exact (insideClean u hu).1 inside
      exact (insideClean u hu).2 ⟨a,eq⟩⟩
    let y : ↥((I∪label '' reserved)ᶜ) := ⟨label q,by
      rintro (inside | ⟨a,ha,eq⟩)
      · exact labelClean q inside
      exact qAvailable (once eq ▸ ha)⟩
    obtain ⟨p⟩ := afterReserved x y
    have still : y.val∈S := stays p (good := fun z=>z.val∈S) (by
      intro a b ha edge
      by_contra outside
      have outsideI : b.val∉I := fun yes=>b.property (Or.inl yes)
      obtain ⟨j,eq⟩ := any_label a.val ha b.val outside outsideI edge
      have fresh : j∉reserved := fun hj=>b.property (Or.inr ⟨j,hj,eq⟩)
      exact missing a.val ha j fresh (by rw [eq];exact edge)) hu
    exact (insideClean (label q) still).2 ⟨q,rfl⟩
  exact recruit_labels_from_attachment G label once I S reserved labelClean insideClean
    exteriorBlock ⟨u,hu,v,hv,uv⟩ twoLabels first afterOne

theorem recruit_minimum {V : Type u} {K : Type v} (G : SimpleGraph V)
    (label : K→V) (once : Function.Injective label)
    (I S : Set V) (reserved : Set K) (labelClean : ∀ a,label a∉I)
    (insideClean : ∀ x∈S,x∉I ∧ x∉Set.range label)
    (exteriorBlock : ∀ x∈S,∀ y,y∉S → y∉I → y∉Set.range label → ¬G.Adj x y)
    (two : ∃ u∈S,∃ v∈S,u≠v) (twoLabels : ∀ a : K,∃ b,b≠a)
    (available : ∃ a,a∉reserved)
    (afterReserved : (G.induce (I∪label '' reserved)ᶜ).Connected)
    (afterOne : ∀ v : V,(G.induce (I∪{v})ᶜ).Connected)
    (inner : (G.induce S).Connected) :
    Nonempty (MinimumConnection (G.induce (I∪Set.range label)ᶜ)
      (fun u a=>G.Adj u.val (label a)) (·∉reserved)) := by
  obtain ⟨x,hx,y,hy,distinct,a,b,ha,xa,yb,ab⟩ :=
    recruit_labels G label once I S reserved labelClean insideClean exteriorBlock
      two twoLabels available afterReserved afterOne
  let transport : (G.induce S) →g (G.induce (I∪Set.range label)ᶜ) := {
    toFun v := ⟨v.val,fun blocked=>blocked.elim (insideClean v.val v.property).1 (insideClean v.val v.property).2⟩
    map_rel' := fun edge=>edge }
  let xS : ↥S := ⟨x,hx⟩
  let yS : ↥S := ⟨y,hy⟩
  have separated : transport xS≠transport yS := fun eq=>distinct (congrArg Subtype.val eq)
  exact choose_connection _ _ _ ⟨transport xS,transport yS,
    ⟨separated,a,b,ha,xa,yb,ab⟩,(inner xS yS).map transport⟩

theorem recruit_minimum_from_attachment {V : Type u} {K : Type v} (G : SimpleGraph V)
    (label : K→V) (once : Function.Injective label)
    (I S : Set V) (reserved : Set K) (labelClean : ∀ a,label a∉I)
    (insideClean : ∀ x∈S,x∉I ∧ x∉Set.range label)
    (exteriorBlock : ∀ x∈S,∀ y,y∉S → y∉I → y∉Set.range label → ¬G.Adj x y)
    (two : ∃ u∈S,∃ v∈S,u≠v) (twoLabels : ∀ a : K,∃ b,b≠a)
    (first : ∃ x∈S,∃ a,a∉reserved ∧ G.Adj x (label a))
    (afterOne : ∀ v : V,(G.induce (I∪{v})ᶜ).Connected)
    (inner : (G.induce S).Connected) :
    Nonempty (MinimumConnection (G.induce (I∪Set.range label)ᶜ)
      (fun u a=>G.Adj u.val (label a)) (·∉reserved)) := by
  obtain ⟨x,hx,y,hy,distinct,a,b,ha,xa,yb,ab⟩ :=
    recruit_labels_from_attachment G label once I S reserved labelClean insideClean exteriorBlock
      two twoLabels first afterOne
  let transport : (G.induce S) →g (G.induce (I∪Set.range label)ᶜ) := {
    toFun v := ⟨v.val,fun blocked=>blocked.elim (insideClean v.val v.property).1 (insideClean v.val v.property).2⟩
    map_rel' := fun edge=>edge }
  let xS : ↥S := ⟨x,hx⟩
  let yS : ↥S := ⟨y,hy⟩
  have separated : transport xS≠transport yS := fun eq=>distinct (congrArg Subtype.val eq)
  exact choose_connection _ _ _ ⟨transport xS,transport yS,
    ⟨separated,a,b,ha,xa,yb,ab⟩,(inner xS yS).map transport⟩

#print axioms recruit_labels
#print axioms recruit_minimum

end Erdos556External.C12ExteriorRecruitment
