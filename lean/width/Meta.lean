import Catalog
import Instances
namespace Data
def heights : Catalog.Heights := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 39, 32, 45, 47, 44, 49, 44, 40, 51, 42, 62, 46, 53, 65, 47, 48, 52, 52, 62, 79, 57, 71, 80, 68, 60, 60, 62, 64, 98, 69, 71, 69, 75, 109, 101, 74, 82, 74, 78, 89, 116, 83, 118, 82, 84, 133, 86, 87, 0, 118, 0, 91, 97, 94, 138, 142, 99, 99, 0, 101, 0, 132, 110, 0, 0, 141, 0, 117, 0, 114]
def reserves : Catalog.Spares :=
  (Friedman.spares.map (fun e => (e.1.1,e.1.2,e.2.map Friedman.Tile.s))).toArray
end Data
