"""Phase XXXI progress bars: the registry is consistent and only audited proofs count."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "phase_xxxi"))

import progress as pg  # noqa: E402


def uniform_registry(obligation):
    return {"categories": [
        {"id": f"C{i}", "title": "t", "subjective_percent": 0,
         "obligations": [dict(obligation, id=f"{obligation['id']}{i}")]}
        for i in range(1, 14)]}


class PhaseXXXIProgressTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audited = pg.audited_names()
        cls.sources = pg.lean_sources()
        cls.rows, cls.errors = pg.evaluate(pg.load_registry(), cls.audited, cls.sources)

    def test_registry_consistent(self):
        self.assertEqual(self.errors, [])

    def test_thirteen_categories(self):
        self.assertEqual(len(self.rows), 13)

    def test_separation_and_classical_problem_open(self):
        by_id = {r[0]: r for r in self.rows}
        self.assertEqual(by_id["C9"][2], 0)
        self.assertEqual(by_id["C12"][2], 0)

    def test_universal_separation_not_discharged_by_phase_xxxv(self):
        # Phase XXXV relates C9.3 to the classical problem (C13.11) without discharging it.
        reg = pg.load_registry()
        status = {o["id"]: o["status"] for c in reg["categories"] for o in c["obligations"]}
        self.assertEqual(status["C9.3"], "open")
        self.assertEqual(status["C12.1"], "open")
        self.assertEqual(status["C13.11"], "proved")

    def test_foundations_do_not_close_the_classical_problem(self):
        # C13 (well-posedness, diagonal bounds) may be discharged while C12 stays open.
        by_id = {r[0]: r for r in self.rows}
        self.assertGreater(by_id["C13"][2], 0)
        self.assertEqual(by_id["C12"][2], 0)

    def test_derivations_never_count(self):
        reg = uniform_registry({"id": "X", "status": "derived",
                                "lean": ["PVNP.DetectorQuadratic.detector_split"]})
        rows, _ = pg.evaluate(reg, self.audited, self.sources)
        self.assertTrue(all(r[2] == 0 for r in rows))

    def test_unaudited_declarations_rejected(self):
        reg = uniform_registry({"id": "Y", "status": "proved",
                                "lean": ["PVNP.NoSuchModule.no_such_theorem"]})
        rows, errors = pg.evaluate(reg, self.audited, self.sources)
        self.assertTrue(all(r[2] == 0 for r in rows))
        self.assertEqual(len(errors), 13 * 2)

    def test_new_theorems_counted(self):
        for name in ("PVNP.Discrete.SweepArith.div_exact_tm",
                     "PVNP.Discrete.SweepArith.fixdiv_tm",
                     "PVNP.DetectorQuadratic.detector_band_quadratic",
                     "PVNP.DetectorQuadratic.device_detector_quadratic",
                     "PVNP.WellPosed.P_ne_NP_iff_forall_exists",
                     "PVNP.WellPosed.hierDiag_not_mem_P_TM",
                     "PVNP.InterferenceOrder.WaveDevice.not_decides",
                     "PVNP.CubeInterface.bigInterface_not_useful",
                     "PVNP.ObligationCore.obligations_core",
                     "PVNP.RepresentationInvariance.separating_invariant_iff",
                     "PVNP.ResourceTransfer.Rep.confinement_dichotomy",
                     "PVNP.ResourceTransfer.four_properties_iff",
                     "PVNP.ResourceTransfer.mem_P_TM_iff_oneBit",
                     "PVNP.GeometricConfinement.meshGrowth_iff",
                     "PVNP.LocalityBarrier.grid_barrier",
                     "PVNP.ObstructionGraph.obstruction_graph"):
            self.assertIn(name, self.audited)
            self.assertTrue(pg.is_declared(name, self.sources))


if __name__ == "__main__":
    unittest.main()
