module Sym.Equiv where
-- module for chapter 2.9 Equivalences

open import Sym.Sum
open import Sym.Prod
open import Sym.Id
open import Agda.Primitive

-- Definition 2.9.1
-- meant as isContr(X) = Sum (c : X) ((x : X) -> (c ＝ x))
isContr : ∀ {ℓ} (X : Set ℓ) -> Set ℓ
isContr X = Σ X (λ c → (x : X) -> (c ＝ x))

-- The singleton type for a : X
singleton : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> Set ℓ
singleton X a = Σ X (λ x → (a ＝ x))

-- Lemma 2.9.2: For any types X and a : X the singleton type singleton X a is contractible
lemma292 : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> isContr(singleton X a)
lemma292 X a = (a , refl a) , (λ {(x , refl a) → refl'})

-- Definition 2.9.3: Pre-Image / Fiber and equivalence
preImage : ∀ {ℓ} {X : Set ℓ} -> {Y : Set ℓ} -> (f : X -> Y) -> (y : Y) -> Set ℓ
preImage {ℓ} {X} f y = Σ X (λ x -> (y ＝ (f x)))

isEquiv : ∀ {ℓ} {X : Set ℓ} -> { Y : Set ℓ} -> (f : X -> Y ) -> Set ℓ
isEquiv {ℓ} {X} {Y} f = Π Y (λ y -> isContr(preImage f y))

-- Definition 2.9.5: Two types X and Y are equivalent if there exists an equivalence between the two Types
_≅_ : ∀ {ℓ} (X Y : Set ℓ) -> Set ℓ
X ≅ Y = Σ (X -> Y) isEquiv

lemma295 : ∀ {ℓ} {X Y : Set ℓ} -> (f : X ≅ Y) -> (Y -> X)
lemma295 {ℓ} {X} {Y} (f , t) = λ { y → fst (fst (t y)) }

