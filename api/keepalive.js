// Runs every few days on a Vercel cron so the free Supabase project never pauses from inactivity.
// Both values are the public ones from config.js; this only reads one row.
module.exports = async (req, res) => {
  try {
    const r = await fetch("https://suvluzqffinzqvboqyqr.supabase.co" + "/rest/v1/docs?select=kind&limit=1", { headers: { apikey: "sb_publishable_-0xLSXgMYvDqmSwYhZVjcw_tJBibeq1" } });
    res.status(r.ok ? 200 : 502).json({ ok: r.ok });
  } catch (e) { res.status(500).json({ ok: false }); }
};
