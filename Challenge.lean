module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
def fiber (f : S → S → Nat) (d : S) := M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0
def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d
def F (t : T) := M.mass (M.rep t)
def properSum (t : T) := M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))
def allPairs (t : T) := (M.shapes.sum fun b => M.n t b * M.index b) ^ 2
def above (d : S) := M.points.sum fun e => if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0
def chainFactor (t : T) := M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b * (if M.order b = 2 * M.order t then M.n b t else 0))
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)
end Model
namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]
def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat := if x + x = 0 then 1 else 0
def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0
def covers (d e : S) : Prop := M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)
instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance
instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y
variable {M Q} (L : M.Quotients Q)
def Quotients.good (u v : S) : Nat := (L.space u).sum fun x => (L.space v).sum fun y => doubleZero (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x - L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) := by sorry
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
theorem map_zero : p.map 0 = 0 := by sorry
theorem map_neg (a : A) : p.map (-a) = -p.map a := by sorry
def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
theorem pre_base (hS : Base S) : Base (p.pre S) := by sorry
theorem image_base (hU : Base U) : Base (p.image U) := by sorry
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) := by sorry
end Base
def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a := by sorry
theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor := Quotient.lift (s := hU.congruence) hV.coset (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))
theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) : hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r := by sorry
theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) : ∃ q, hU.project hV le q = t := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
theorem extLabel_injective (hS : Base S) (q r : hS.Factor) : p.extLabel hS q = p.extLabel hS r ↔ q = r := by sorry
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by sorry
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
def two (s : Point B) (q : Space s) (a : B) : Prop := squareSpan q (s.property.coset a)
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
def related (s : Point B) (q : Space s) (t : Point B) : Prop := Model.invElt q ∧ t.val = two s q
theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) : ∃ t, ∀ f, related s q f ↔ t = f := by sorry
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) : Model.invElt q ∧ M.covers s t := by sorry
theorem down (s t : Point B) (ht : M.covers s t) : ∃ q, ∀ r, related s r t ↔ q = r := by sorry
noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
def span (a t : A) : Prop := ∀ U, Base U → U a → U t
theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by sorry
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] := Sum {_s : Point A // True} (Sigma (Space (B := B)))
abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B
def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q
def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b
end Lattice
end Dicyclic.Inversion
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
theorem zero (f : Hom s t) : f.map 0 = 0 := by sorry
theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by sorry
def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩
theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : ∀ a, (f.image u le).val a → t.val a := by sorry
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop := tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)
noncomputable def cyclicInternal (d : Domain A) (z : A) := restrict (points d) (fun s => Cyclic z (inner s.val))
noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) : Domain (squareSpan_base hz).Factor := quotientDomain d (squareSpan_base hz).congruence
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
def cyclicDomain (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) : (x+y).val • a = x.val • a + y.val • a := by sorry
variable {k : Nat} [NeZero k]
def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k
theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by sorry
omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) : (2*k) • b = 0 := by sorry
def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) := (x.1 - x.2.val • b, x.2)
theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) : shear k b (x+y) = shear k b x + shear k b y := by sorry
def halve (a : Fin (2*k)) := Fin.ofNat k a.val
theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by sorry
theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by sorry
theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by sorry
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩
theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) : ∃ b, (2^j) • b = x := by sorry
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type) [IntModule R] : Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) := reduced (Prod.ext (AddCommMonoid.zero_add _) hx) (b := ((0 : R), Classical.choose (shortest_root e j x hx hs))) (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))
namespace TwoFactors
def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left
theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by sorry
def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]
def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)
theorem toggle_iso (a : A) (h : a+a=0) : Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧ (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by sorry
def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)
end TwoFactors
end Dicyclic.Types
end
section -- PSOS
namespace Dicyclic.PSOS
def rows (n d a : Nat) : Prop := a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n
def allRows (n : Nat) (a : Nat → Nat) : Prop := ∀ d, d ∣ n → rows n d (a d)
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)
def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])
def groups (D : Domain A) (z : A) := restrict (predicates (doubleDom D)) (Sub z)
def order (D : Domain A) (H : A × Bool → Prop) := sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))
def counts (D : Domain A) (z : A) (q : Nat) := sz (groups D z) (fun H => order D H.val = q)
def flag (p : Prop) : Nat := if p then 1 else 0
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
def top (A : Type) [IntModule A] : Point A := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩
def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t
theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by sorry
variable {x : A} {m : Nat}
def cyc (x y : A) := ∃ i : Nat, i • x = y
theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) := by sorry
def cycPt (D : Domain A) (x : A) : Point A := ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩
def pull (s : Point A) (u : Point (Space s)) : Point A := ⟨fun x => u.val (s.property.coset x), ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩
def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p
def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def tor (D : Domain A) (q : Nat) := size D (torsion A q)
def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d
def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0
def meet (s t : Point A) : Point A := ⟨fun a => s.val a ∧ t.val a, ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1, t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩
def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩
def cyclicOrIndexThree (D : Domain A) := (∃ x : A, IsOrd x D.card) ∨ ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin n, f (x+y) = f x + f y
def productModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y
end
end Dicyclic.OrderTypes
end
section -- Birkhoff
namespace Dicyclic.Birkhoff
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {p n m : Nat} {s t u : Point A} {x : A}
variable (d : Domain A)
theorem pow_dvd_order (hp : Prime p) (h : m ∣ p^n) : ∃ r ≤ n, m = p^r := by sorry
include d in
theorem ord_pow (hp : Prime p) (hx : p^(n+1) • x = 0) (hn : p^n • x ≠ 0) : IsOrd x (p^(n+1)) := by sorry
def incl (s t : Point A) : Prop := ∀ a, s.val a → t.val a
def tors (s : Point A) (r : Nat) (a : A) := s.val a ∧ r • a = 0
def kerSize (s : Point A) (r : Nat) := sz d (tors s r)
def good (p n : Nat) (s : Point A) (a : A) := p^(n+1) • a = 0 ∧ ¬ s.val (p^n • a)
def extend (s : Point A) (a : A) := Types.join s (cycPt d a)
theorem ext_left (s : Point A) (a : A) : incl s (extend d s a) := by sorry
theorem ext_self (s : Point A) (a : A) : (extend d s a).val a := by sorry
theorem ext_le (s t : Point A) (a : A) : incl (extend d s a) t ↔ incl s t ∧ t.val a := by sorry
theorem ext_coset (s : Point A) (a b : A) : (extend d s a).val b ↔ cyc (s.property.coset a) (s.property.coset b) := by sorry
include d in
theorem coset_order (hp : Prime p) (hg : good p n s x) : IsOrd (s.property.coset x) (p^(n+1)) := by sorry
theorem ext_size (hp : Prime p) (hg : good p n s x) : size d (extend d s x) = size d s * p^(n+1) := by sorry
theorem multiple_kill {r l : Nat} (h : r ∣ l) (he : r • x = 0) : l • x = 0 := by sorry
theorem power_cancel (hp : Prime p) (r i l : Nat) : p^l ∣ p^r * i ↔ p^(l-r) ∣ i := by sorry
theorem tors_fiber (s t : Point A) (h : incl s t) (x : A) (hx : t.val x) (r : Nat) (hr : r • x = 0) : sz d (fun a => tors t r a ∧ s.property.coset a = s.property.coset x) = kerSize d s r := by sorry
theorem ext_tors (hp : Prime p) (hg : good p n s x) (k : Nat) : kerSize d (extend d s x) (p^k) = kerSize d s (p^k) * p^(min k (n+1)) := by sorry
def mass (k : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => mass k ns + min k (n+1)
def width (k : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => width k ns + if k ≤ n then 1 else 0
theorem mass_succ (k : Nat) (ns : List Nat) : mass (k+1) ns = mass k ns + width k ns := by sorry
theorem mass_one (ns : List Nat) : mass 1 ns = ns.length := by sorry
def longEnough (k : Nat) (ns : List Nat) := ∀ i ∈ ns, k ≤ i
def Ordered : List Nat → Prop
  | [] => True
  | n :: ns => longEnough n ns ∧ Ordered ns
inductive Frame (p : Nat) : List Nat → Point A → Prop where
  | nil : Frame p [] (bot A)
  | cons {n : Nat} {ns : List Nat} {s : Point A} {x : A}
      (old : Frame p ns s) (hs : longEnough n ns)
      (hg : good p n s x) : Frame p (n::ns) (extend d s x)
variable {ns : List Nat}
theorem Frame.ordered (hf : Frame d p ns s) : Ordered ns := by sorry
theorem Frame.ker (hp : Prime p) (hf : Frame d p ns s) (k : Nat) : kerSize d s (p^k) = p^(mass k ns) := by sorry
theorem Frame.card (hp : Prime p) (hf : Frame d p ns s) : size d s = p^((ns.map (· + 1)).sum) := by sorry
theorem Frame.head_lift (hp : Prime p) (hf : Frame d p ns s) (hl : longEnough n ns) (y : A) (hy : tors s p y) : ∃ a, s.val a ∧ p^n • a = y := by sorry
theorem bad_count (hp : Prime p) (hf : Frame d p ns s) (hl : longEnough n ns) (le : incl s t) : sz d (fun x => tors t (p^(n+1)) x ∧ s.val (p^n • x)) = kerSize d t (p^n) * p^(ns.length) := by sorry
def options (d : Domain A) (p n j : Nat) (t : Point A) := kerSize d t (p^(n+1)) - kerSize d t (p^n) * p^j
theorem extension_count (hp : Prime p) (hf : Frame d p ns s) (hl : longEnough n ns) (le : incl s t) : sz d (fun a => good p n s a ∧ t.val a) = options d p n ns.length t := by sorry
def walk (p : Nat) : List Nat → (Point A → Nat) → Nat
  | [], w => w (bot A)
  | n :: ns, w => walk p ns (fun s => d.sum fun a =>
      if good p n s a then w (extend d s a) else 0)
theorem walk_congr (ho : Ordered ns) (f g : Point A → Nat) (he : ∀ s, Frame d p ns s → f s = g s) : walk d p ns f = walk d p ns g := by sorry
theorem walk_mul (p : Nat) (ns : List Nat) (f : Point A → Nat) (w : Nat) : walk d p ns (fun s => f s * w) = walk d p ns f * w := by sorry
theorem walk_zero (p : Nat) (ns : List Nat) : walk d p ns (fun _ => 0) = 0 := by sorry
theorem walk_sum {Y : Type} (e : Domain Y) (p : Nat) (ns : List Nat) (f : Y → Point A → Nat) : walk d p ns (fun s => e.sum fun y => f y s) = e.sum fun y => walk d p ns (f y) := by sorry
def paths (p : Nat) (ns : List Nat) (s : Point A) := walk d p ns (fun u => if s = u then 1 else 0)
theorem paths_zero (ho : Ordered ns) (hf : ¬ Frame d p ns s) : paths d p ns s = 0 := by sorry
def num (d : Domain A) (p : Nat) (t : Point A) : List Nat → Nat
  | [] => 1
  | n::ns => num d p t ns * options d p n ns.length t
theorem walk_in (hp : Prime p) (ho : Ordered ns) (t : Point A) : walk d p ns (ind (fun s => incl s t)) = num d p t ns := by sorry
def raw (p : Nat) (xs : List Nat) : List Nat → Nat
  | [] => 1
  | n::ns => raw p xs ns * (p^mass n xs * (p^width n xs - p^ns.length))
theorem Frame.num_eq {xs : List Nat} (hp : Prime p) (ht : Frame d p xs t) (ys : List Nat) : num d p t ys = raw p xs ys := by sorry
theorem width_length (h : longEnough n ns) : width n ns = ns.length := by sorry
theorem width_le (n : Nat) (ns : List Nat) : width n ns ≤ ns.length := by sorry
theorem raw_pos (hp : Prime p) (ho : Ordered ns) {xs : List Nat} (hw : ∀ n, width n ns ≤ width n xs) : 0 < raw p xs ns := by sorry
theorem walk_dispatch (p : Nat) (ns : List Nat) (t : Point A) : walk d p ns (ind (fun u => incl u t)) = (points d).sum (fun s => if incl s t then paths d p ns s else 0) := by sorry
theorem paths_frame (hp : Prime p) (hf : Frame d p ns s) : paths d p ns s = raw p ns ns := by sorry
def count (p : Nat) (t : Point A) (ys : List Nat) := sz (points d) (fun s => Frame d p ys s ∧ incl s t)
theorem frame_count {xs ys : List Nat} (hp : Prime p) (ht : Frame d p xs t) (ho : Ordered ys) : count d p t ys * raw p ys ys = raw p xs ys := by sorry
theorem count_by_generators {xs ys : List Nat} (hp : Prime p) (ht : Frame d p xs t) (ho : Ordered ys) : count d p t ys = raw p xs ys / raw p ys ys := by sorry
def vectors (p n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => vectors p n k * (p^n-p^k)
def gaussian (p n k : Nat) := vectors p n k / vectors p k k
theorem vectors_step (p n k : Nat) : vectors p (n+1) (k+1) = vectors p n k * p^k * (p^(n+1) - 1) := by sorry
theorem vectors_pivot (hp : Prime p) {k : Nat} (hk : k ≤ n) : vectors p (n+1) (k+1) = vectors p n (k+1) + vectors p n k * p^k * (p^(k+1)-1) * p^(n-k) := by sorry
theorem vectors_dvd (hp : Prime p) (n k : Nat) (h : k ≤ n) : vectors p k k ∣ vectors p n k := by sorry
theorem vectors_positive (hp : Prime p) (n : Nat) : 0 < vectors p n n := by sorry
def rows (Y : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | h+1 => List.replicate (Y i - Y (i+1)) i ++ rows Y (i+1) h
structure Profile (Y : Nat → Nat) (h : Nat) : Prop where
  down : ∀ i, Y (i+1) ≤ Y i
  stop : ∀ i, h ≤ i → Y i = 0
variable {Y : Nat → Nat}
theorem rows_length {i h : Nat} (hy : Profile Y (i+h)) : (rows Y i h).length = Y i := by sorry
theorem rows_long (Y : Nat → Nat) (i h : Nat) : longEnough i (rows Y i h) := by sorry
theorem rows_ordered (Y : Nat → Nat) (i h : Nat) : Ordered (rows Y i h) := by sorry
theorem rows_width {i h : Nat} (hy : Profile Y (i+h)) (j : Nat) (hj : i ≤ j) : width j (rows Y i h) = Y j := by sorry
theorem raw_block (p i : Nat) (xs zs : List Nat) (q : Nat) (hl : zs.length ≤ width i xs) : raw p xs (List.replicate q i ++ zs) = raw p xs zs * (p^mass i xs * p^zs.length)^q * vectors p (width i xs - zs.length) q := by sorry
def grouped (p : Nat) (X Y : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | h+1 =>
    let q := Y i - Y (i+1)
    grouped p X Y (i+1) h * p^((X i + q)*Y (i+1)) * vectors p (X i - Y (i+1)) q
theorem raw_grouped {i h : Nat} (hy : Profile Y (i+h)) (p : Nat) (xs : List Nat) (hw : ∀ j, Y j ≤ width j xs) : raw p xs (rows Y i h) = p^(mass i xs * Y i) * grouped p (fun j => width j xs) Y i h := by sorry
def product (p : Nat) (X Y : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => product p X Y (i+1) h *
      p^(Y (i+1) * (X i - Y i)) *
      gaussian p (X i - Y (i+1)) (Y i - Y (i+1))
theorem grouped_factor {X : Nat → Nat} (hp : Prime p) (hxy : ∀ j, Y j ≤ X j) (i h : Nat) : grouped p X Y i h = grouped p Y Y i h * product p X Y i h := by sorry
theorem mass_zero (xs : List Nat) : mass 0 xs = 0 := by sorry
theorem birkhoff {xs : List Nat} {h : Nat} (hp : Prime p) (ht : Frame d p xs t) (hy : Profile Y h) (hw : ∀ i, Y i ≤ width i xs) : count d p t (rows Y 0 h) = product p (fun i => width i xs) Y 0 h := by sorry
theorem hom_smul (f : Hom s t) (a : A) (ha : s.val a) (i : Nat) : f.map (i • a) = i • f.map a := by sorry
theorem Frame.transfer (hf : Frame d p ns s) (e : Iso s t) : Frame d p ns t := by sorry
include d in
theorem decompose_unique (hp : Prime p) (hg : good p n s x) {u v : A} (hu : s.val u) (hv : s.val v) {i j : Nat} (e : u + i • x = v + j • x) : u = v ∧ i % (p^(n+1)) = j % (p^(n+1)) := by sorry
theorem splitAt (d : Domain A) (s : Point A) (x : A) (a : A) (ha : (extend d s x).val a) : ∃ w : A × Nat, s.val w.1 ∧ w.1 + w.2 • x = a := by sorry
def extendMap (s : Point A) (x y : A) (f : A → A) (a : A) : A :=
  if h : (extend d s x).val a then
    let w := Classical.choose (splitAt d s x a h)
    f w.1 + w.2 • y
  else 0
theorem extendMap_eq (hp : Prime p) (hg : good p n s x) {y : A} (hy : p^(n+1) • y = 0) (f : A → A) {a : A} (ha : s.val a) (i : Nat) : extendMap d s x y f (a + i • x) = f a + i • y := by sorry
def extendHom (hp : Prime p) (hg : good p n s x) {y : A}
    (hy : good p n t y) (f : Hom s t) : Hom (extend d s x) (extend d t y) where
  map := extendMap d s x y f.map
  mem := by
    rintro _ ⟨a, _, ha, ⟨i,rfl⟩, rfl⟩
    rw [extendMap_eq d hp hg hy.1 f.map ha]
    exact ⟨_,_,f.mem _ ha,⟨i,rfl⟩,rfl⟩
  plus := by
    rintro _ _ ⟨a, _, ha, ⟨i,rfl⟩, rfl⟩ ⟨b, _, hb, ⟨j,rfl⟩, rfl⟩
    rw [extendMap_eq d hp hg hy.1 f.map ha, extendMap_eq d hp hg hy.1 f.map hb,
      show a + i • x + (b + j • x) = a+b+(i+j) • x by rw [NatModule.add_nsmul]; grind -abstractProof,
      extendMap_eq d hp hg hy.1 f.map (s.property.plus ha hb), f.plus _ _ ha hb, NatModule.add_nsmul]
    grind -abstractProof
def extendIso (hp : Prime p) (hg : good p n s x) {y : A}
    (hy : good p n t y) (e : Iso s t) : Iso (extend d s x) (extend d t y) where
  f := extendHom d hp hg hy e.f
  g := extendHom d hp hy hg e.g
  left := by
    rintro _ ⟨a, _, ha, ⟨i,rfl⟩, rfl⟩
    dsimp only [extendHom]
    rw [extendMap_eq d hp hg hy.1 e.f.map ha,
      extendMap_eq d hp hy hg.1 e.g.map (e.f.mem a ha), e.left _ ha]
  right := by
    rintro _ ⟨a, _, ha, ⟨i,rfl⟩, rfl⟩
    dsimp only [extendHom]
    rw [extendMap_eq d hp hy hg.1 e.g.map ha,
      extendMap_eq d hp hg hy.1 e.f.map (e.g.mem a ha), e.right _ ha]
theorem Frame.classify (hp : Prime p) (hf : Frame d p ns s) (ht : Frame d p ns t) : tag s = tag t := by sorry
theorem Frame.iff_tag (hp : Prime p) (hf : Frame d p ns s) (u : Point A) : Frame d p ns u ↔ tag u = tag s := by sorry
def Pure (p : Nat) (s t : Point A) := ∀ (r : Nat) a, t.val a → s.val (p^r • a) → ∃ b, s.val b ∧ p^r • b = p^r • a
def Killed (p m : Nat) (s t : Point A) := ∀ a, t.val a → s.val (p^m • a)
theorem pure_extend (hp : Prime p) (_le : incl s t) (h : Pure p s t) (hk : Killed p (n+1) s t) (hx : t.val x) (hg : good p n s x) : Pure p (extend d s x) t := by sorry
theorem decompose_aux {s t : Point A} {m : Nat} {ns : List Nat} (hp : Prime p) (le : incl s t) (h : Pure p s t) (hk : Killed p m s t) (hf : Frame d p ns s) (hl : ∀ j ∈ ns, m ≤ j+1) : ∃ ls, Frame d p ls t := by sorry
termination_by size d t - size d s
decreasing_by unfold size sz; dsimp only [x] at hse; omega
theorem primary_decomposition (hp : Prime p) (hk : ∀ x, t.val x → p^m • x = 0) : ∃ ls, Frame d p ls t := by sorry
def layer (p i : Nat) (s : Point A) (b : A) := ∃ a, tors s (p^(i+1)) a ∧ p^i • a = b
theorem Frame.layer_card (hp : Prime p) (hf : Frame d p ns s) (i : Nat) : sz d (layer p i s) = p^(width i ns) := by sorry
theorem width_mono {xs ys : List Nat} (hp : Prime p) (hs : Frame d p ys s) (ht : Frame d p xs t) (le : incl s t) (i : Nat) : width i ys ≤ width i xs := by sorry
theorem Frame.width_eq {xs ys : List Nat} (hp : Prime p) (hs : Frame d p ys s) (ht : Frame d p xs t) (he : tag s = tag t) (i : Nat) : width i ys = width i xs := by sorry
theorem raw_nonzero_shape {xs : List Nat} {h : Nat} (hp : Prime p) (ht : Frame d p xs t) (hy : Profile Y h) : 0 < count d p t (rows Y 0 h) ↔ ∀ i, Y i ≤ width i xs := by sorry
theorem width_down (ns : List Nat) (i : Nat) : width (i+1) ns ≤ width i ns := by sorry
theorem width_empty (ns : List Nat) (h : ∀ i ∈ ns, i < n) : width n ns = 0 := by sorry
theorem list_profile (ns : List Nat) : ∃ h, Profile (fun i => width i ns) h := by sorry
theorem ordered_unique {xs ys : List Nat} (hx : Ordered xs) (hy : Ordered ys) (he : ∀ i, width i xs = width i ys) : xs = ys := by sorry
theorem recover {h : Nat} (ho : Ordered ns) (hy : Profile (fun i => width i ns) h) : rows (fun i => width i ns) 0 h = ns := by sorry
theorem actual_count {xs ys : List Nat} (hp : Prime p) (_ht : Frame d p xs t) (hs : Frame d p ys s) : (model d).n (tag t) (tag s) = count d p t ys := by sorry
theorem type_formula {xs ys : List Nat} {h : Nat} (hp : Prime p) (ht : Frame d p xs t) (hs : Frame d p ys s) (hy : Profile (fun i => width i ys) h) : (model d).n (tag t) (tag s) = if ∀ i, width i ys ≤ width i xs then product p (fun i => width i xs) (fun i => width i ys) 0 h else 0 := by sorry
def Mono (s : Point A) : Prop := ∃ a, s.val = span a
include d in
theorem cyc_span (a : A) : cyc a = span a := by sorry
theorem primary_cyclic (hp : Prime p) (hf : Frame d p ns s) : Mono s ↔ ns.length ≤ 1 := by sorry
def part (s : Point A) (m : Nat) : Point A :=
  ⟨tors s m, by
    constructor
    · exact ⟨s.property.zero, NatModule.nsmul_zero _⟩
    · rintro a b ⟨ha,h⟩ ⟨hb,k⟩
      exact ⟨s.property.plus ha hb, by rw [NatModule.nsmul_add, h, k, AddCommMonoid.zero_add]⟩
    · rintro a ⟨ha,h⟩
      exact ⟨s.property.neg ha, by
        rw [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_neg,
          IntModule.zsmul_natCast_eq_nsmul, h, AddCommGroup.neg_zero]⟩⟩
def ann (s : Point A) (m : Nat) := ∀ a, s.val a → m • a = 0
def cut (m n : Nat) (x : A) : A := (Nat.extendedGcd m n).coeffB • (n • x)
theorem cut_mem (m n : Nat) {s : Point A} (hx : s.val x) : s.val (cut m n x) := by sorry
theorem cut_add (m n : Nat) (x y : A) : cut m n (x+y) = cut m n x + cut m n y := by sorry
theorem bezout (hc : m.Coprime n) (x : A) : (Nat.extendedGcd m n).coeffA • (m • x) + cut m n x = x := by sorry
theorem cut_of_left (hc : m.Coprime n) (h : m • x = 0) : cut m n x = x := by sorry
theorem cut_of_right (m : Nat) (h : n • x = 0) : cut m n x = 0 := by sorry
theorem cut_kill (h : (m*n) • x = 0) : m • cut m n x = 0 := by sorry
theorem cut_split (hc : m.Coprime n) (h : (m*n) • x = 0) : cut m n x + cut n m x = x := by sorry
theorem cut_pair (hc : m.Coprime n) {x y : A} (hx : m • x = 0) (hy : n • y = 0) : cut m n (x+y) = x := by sorry
theorem join_parts (hc : m.Coprime n) (h : ann s (m*n)) : Types.join (part s m) (part s n) = s := by sorry
theorem left_part (hc : m.Coprime n) (hs : ann s m) (ht : ann t n) : part (Types.join s t) m = s := by sorry
theorem join_comm (s t : Point A) : Types.join s t = Types.join t s := by sorry
theorem right_part (hc : m.Coprime n) (hs : ann s m) (ht : ann t n) : part (Types.join s t) n = t := by sorry
def isoPart (e : Iso s t) (m : Nat) : Iso (part s m) (part t m) where
  f := ⟨e.f.map, fun a h => ⟨e.f.mem _ h.1, by rw [← hom_smul e.f a h.1, h.2, e.f.zero]⟩,
    fun _ _ h k => e.f.plus _ _ h.1 k.1⟩
  g := ⟨e.g.map, fun a h => ⟨e.g.mem _ h.1, by rw [← hom_smul e.g a h.1, h.2, e.g.zero]⟩,
    fun _ _ h k => e.g.plus _ _ h.1 k.1⟩
  left := fun _ h => e.left _ h.1
  right := fun _ h => e.right _ h.1
variable {v : Point A}
def combineHom (hc : m.Coprime n) (hs : ann s m) (ht : ann t n)
    (f : Hom s u) (g : Hom t v) : Hom (Types.join s t) (Types.join u v) where
  map a := f.map (cut m n a) + g.map (cut n m a)
  mem := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [cut_pair hc (hs _ hx) (ht _ hy), AddCommMonoid.add_comm x y,
      cut_pair hc.symm (ht _ hy) (hs _ hx)]
    exact ⟨_,_,f.mem _ hx,g.mem _ hy,rfl⟩
  plus := by
    rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨a,b,ha,hb,rfl⟩
    rw [cut_add, cut_add n m (x+y) (a+b),
      cut_pair hc (hs _ hx) (ht _ hy), cut_pair hc (hs _ ha) (ht _ hb),
      AddCommMonoid.add_comm x y, AddCommMonoid.add_comm a b,
      cut_pair hc.symm (ht _ hy) (hs _ hx), cut_pair hc.symm (ht _ hb) (hs _ ha),
      f.plus _ _ hx ha, g.plus _ _ hy hb]
    grind -abstractProof
theorem combineHom_apply (hc : m.Coprime n) (hs : ann s m) (ht : ann t n) (f : Hom s u) (g : Hom t v) {x y : A} (hx : s.val x) (hy : t.val y) : (combineHom hc hs ht f g).map (x+y) = f.map x + g.map y := by sorry
def combineIso (hc : m.Coprime n) (hs : ann s m) (ht : ann t n)
    (hu : ann u m) (hv : ann v n) (e : Iso s u) (r : Iso t v) :
    Iso (Types.join s t) (Types.join u v) where
  f := combineHom hc hs ht e.f r.f
  g := combineHom hc hu hv e.g r.g
  left := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [combineHom_apply _ _ _ _ _ hx hy,
      combineHom_apply _ _ _ _ _ (e.f.mem _ hx) (r.f.mem _ hy), e.left _ hx, r.left _ hy]
  right := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [combineHom_apply _ _ _ _ _ hx hy,
      combineHom_apply _ _ _ _ _ (e.g.mem _ hx) (r.g.mem _ hy), e.right _ hx, r.right _ hy]
theorem tag_parts (hc : m.Coprime n) (hs : ann s (m*n)) (ht : ann t (m*n)) : tag s = tag t ↔ tag (part s m) = tag (part t m) ∧ tag (part s n) = tag (part t n) := by sorry
theorem tag_ann (he : tag s = tag t) (hs : ann s m) : ann t m := by sorry
theorem tag_count (s t : Point A) : (model d).n (tag t) (tag s) = sz (points d) (fun u => tag u = tag s ∧ incl u t) := by sorry
theorem rect_size {X Y : Type} (a : Domain X) (b : Domain Y) (f : X → Prop) (g : Y → Prop) : sz (prodDomain a b) (fun x => f x.1 ∧ g x.2) = sz a f * sz b g := by sorry
theorem part_incl (h : incl s t) (m : Nat) : incl (part s m) (part t m) := by sorry
theorem factor_count (hc : m.Coprime n) (ht : ann t (m*n)) (hs : ann s (m*n)) : (model d).n (tag t) (tag s) = (model d).n (tag (part t m)) (tag (part s m)) * (model d).n (tag (part t n)) (tag (part s n)) := by sorry
theorem mono_join (hc : m.Coprime n) (hs : ann s m) (ht : ann t n) (h₁ : Mono s) (h₂ : Mono t) : Mono (Types.join s t) := by sorry
theorem mono_part (hc : m.Coprime n) (hs : ann s (m*n)) (h : Mono s) : Mono (part s m) := by sorry
theorem cyclic_parts (hc : m.Coprime n) (hs : ann s (m*n)) : Mono s ↔ Mono (part s m) ∧ Mono (part s n) := by sorry
theorem generated_types {h : Nat} (hp : Prime p) (ht : ann t (p^h)) (s : Point A) (le : incl s t) : ∃ Y, Profile Y h ∧ Frame d p (rows Y 0 h) s := by sorry
theorem profile_unique {h : Nat} {X Y : Nat → Nat} (hp : Prime p) (hx : Profile X h) (hy : Profile Y h) (hs : Frame d p (rows X 0 h) s) (ht : Frame d p (rows Y 0 h) t) (he : tag s = tag t) : X = Y := by sorry
theorem cyclic_profile {h : Nat} (hp : Prime p) (hy : Profile Y h) (hs : Frame d p (rows Y 0 h) s) (z : A) : Cyclic z (inner s.val) ↔ Y 0 ≤ 1 := by sorry
end
end Dicyclic.Birkhoff
end
